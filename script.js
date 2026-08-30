/* ============================================================
   MINI INTERPRETER — supports a JS subset needed for search/sort:
   function decl, var/let, if/else, for, while, return,
   arrays & indexing, arithmetic/logical/compare ops, push/pop/length,
   recursion (for merge sort). Produces a flat trace[] of step events.
   ============================================================ */

class DSAInterpreter{
  constructor(){ this.reset(); }
  reset(){
    this.trace = [];
    this.heapId = 0;
    this.heap = {};
    this.opCount = 0;
    this.compareCount = 0;
    this.callCount = 0;
    this.allocCount = 0;
    this.maxDepth = 0;
    this.peakCells = 0;
    this.curCells = 0;
    this.callId = 0;
    this.STEP_LIMIT = 60000;
  }

  parse(source){
    this.tokens = this.tokenize(source);
    this.pos = 0;
    const body = [];
    while(!this.isAtEnd()) body.push(this.parseStatement());
    this.functions = {};
    for(const st of body){ if(st.type === 'FunctionDecl') this.functions[st.name] = st; }
    this.topLevel = body.filter(s => s.type !== 'FunctionDecl');
    return this.functions;
  }

  tokenize(src){
    const toks = [];
    let i = 0, line = 1;
    const isDigit = c => /[0-9]/.test(c);
    const isIdStart = c => /[A-Za-z_$]/.test(c);
    const isId = c => /[A-Za-z0-9_$]/.test(c);
    while(i < src.length){
      let c = src[i];
      if(c === '\n'){ line++; i++; continue; }
      if(/\s/.test(c)){ i++; continue; }
      if(c === '/' && src[i+1] === '/'){ while(i<src.length && src[i] !== '\n') i++; continue; }
      if(c === '/' && src[i+1] === '*'){ i+=2; while(i<src.length && !(src[i]==='*'&&src[i+1]==='/')){ if(src[i]==='\n')line++; i++; } i+=2; continue; }
      if(isDigit(c) || (c==='.' && isDigit(src[i+1]))){
        let start = i;
        while(isDigit(src[i])) i++;
        if(src[i] === '.'){ i++; while(isDigit(src[i])) i++; }
        toks.push({type:'num', value:parseFloat(src.slice(start,i)), line}); continue;
      }
      if(c === '"' || c === "'"){
        let quote = c; i++; let start = i;
        while(i<src.length && src[i] !== quote){ if(src[i]==='\\') i++; i++; }
        toks.push({type:'str', value:src.slice(start,i), line}); i++; continue;
      }
      if(isIdStart(c)){
        let start = i;
        while(i<src.length && isId(src[i])) i++;
        let word = src.slice(start,i);
        const kw = ['function','let','const','var','if','else','for','while','return','true','false','null','break','continue'];
        toks.push({type: kw.includes(word)?'kw':'id', value: word, line});
        continue;
      }
      const three = src.slice(i,i+3);
      const two = src.slice(i,i+2);
      if(['===','!==','>>>'].includes(three)){ toks.push({type:'op',value:three,line}); i+=3; continue; }
      if(['==','!=','<=','>=','&&','||','++','--','+=','-=','*=','/=','=>'].includes(two)){ toks.push({type:'op',value:two,line}); i+=2; continue; }
      if('+-*/%=<>!(){}[];,.:&|^'.includes(c)){ toks.push({type:'op',value:c,line}); i++; continue; }
      i++;
    }
    toks.push({type:'eof', value:null, line});
    return toks;
  }

  peek(){ return this.tokens[this.pos]; }
  isAtEnd(){ return this.peek().type === 'eof'; }
  advance(){ return this.tokens[this.pos++]; }
  check(type,val){ const t = this.peek(); return t.type===type && (val===undefined || t.value===val); }
  match(type,val){ if(this.check(type,val)) return this.advance(); return null; }
  expect(type,val){ if(this.check(type,val)) return this.advance(); throw new Error(`Line ${this.peek().line}: expected ${val||type}, got '${this.peek().value}'`); }

  parseStatement(){
    if(this.match('kw','function')) return this.parseFunctionDecl();
    if(this.match('kw','let') || this.match('kw','const') || this.match('kw','var')) return this.parseVarDecl();
    if(this.match('kw','if')) return this.parseIf();
    if(this.match('kw','for')) return this.parseFor();
    if(this.match('kw','while')) return this.parseWhile();
    if(this.match('kw','return')){
      let val = null;
      if(!this.check('op',';')) val = this.parseExpression();
      this.match('op',';');
      return {type:'Return', value: val};
    }
    if(this.match('op','{')) return this.parseBlockRest();
    if(this.match('kw','break')){ this.match('op',';'); return {type:'Break'}; }
    if(this.match('kw','continue')){ this.match('op',';'); return {type:'Continue'}; }
    const line = this.peek().line;
    const expr = this.parseExpression();
    this.match('op',';');
    return {type:'ExprStmt', expr, line};
  }

  parseBlockRest(){
    const stmts = [];
    while(!this.check('op','}') && !this.isAtEnd()) stmts.push(this.parseStatement());
    this.expect('op','}');
    return {type:'Block', body: stmts};
  }
  parseBlockOrStmt(){
    if(this.match('op','{')) return this.parseBlockRest();
    return {type:'Block', body:[this.parseStatement()]};
  }

  parseFunctionDecl(){
    const name = this.expect('id').value;
    this.expect('op','(');
    const params = [];
    if(!this.check('op',')')){ do{ params.push(this.expect('id').value); } while(this.match('op',',')); }
    this.expect('op',')');
    this.expect('op','{');
    const body = this.parseBlockRest();
    return {type:'FunctionDecl', name, params, body};
  }

  parseVarDecl(){
    const decls = [];
    do{
      const name = this.expect('id').value;
      let init = null;
      if(this.match('op','=')) init = this.parseExpression();
      decls.push({name, init});
    } while(this.match('op',','));
    this.match('op',';');
    return {type:'VarDecl', decls};
  }

  parseIf(){
    this.expect('op','(');
    const cond = this.parseExpression();
    this.expect('op',')');
    const then = this.parseBlockOrStmt();
    let alt = null;
    if(this.match('kw','else')){
      alt = this.check('kw','if') ? (this.advance(), this.parseIf()) : this.parseBlockOrStmt();
    }
    return {type:'If', cond, then, alt};
  }

  parseFor(){
    this.expect('op','(');
    let init = null;
    if(!this.check('op',';')){
      if(this.match('kw','let') || this.match('kw','var') || this.match('kw','const')) init = this.parseVarDecl();
      else { init = {type:'ExprStmt', expr:this.parseExpression()}; this.match('op',';'); }
    } else this.advance();
    let cond = null;
    if(!this.check('op',';')) cond = this.parseExpression();
    this.expect('op',';');
    let update = null;
    if(!this.check('op',')')) update = this.parseExpression();
    this.expect('op',')');
    const body = this.parseBlockOrStmt();
    return {type:'For', init, cond, update, body};
  }

  parseWhile(){
    this.expect('op','(');
    const cond = this.parseExpression();
    this.expect('op',')');
    const body = this.parseBlockOrStmt();
    return {type:'While', cond, body};
  }

  parseExpression(){ return this.parseAssign(); }
  parseAssign(){
    const left = this.parseLogicalOr();
    if(this.check('op','=') || this.check('op','+=') || this.check('op','-=') || this.check('op','*=') || this.check('op','/=')){
      const op = this.advance().value;
      const right = this.parseAssign();
      return {type:'Assign', op, target:left, value:right};
    }
    return left;
  }
  parseLogicalOr(){
    let left = this.parseLogicalAnd();
    while(this.check('op','||')){ this.advance(); left = {type:'Logical',op:'||',left,right:this.parseLogicalAnd()}; }
    return left;
  }
  parseLogicalAnd(){
    let left = this.parseEquality();
    while(this.check('op','&&')){ this.advance(); left = {type:'Logical',op:'&&',left,right:this.parseEquality()}; }
    return left;
  }
  parseEquality(){
    let left = this.parseRelational();
    while(this.check('op','==')||this.check('op','!=')||this.check('op','===')||this.check('op','!==')){
      const op = this.advance().value; left = {type:'Binary',op,left,right:this.parseRelational()};
    }
    return left;
  }
  parseRelational(){
    let left = this.parseAdditive();
    while(this.check('op','<')||this.check('op','>')||this.check('op','<=')||this.check('op','>=')){
      const op = this.advance().value; left = {type:'Binary',op,left,right:this.parseAdditive()};
    }
    return left;
  }
  parseAdditive(){
    let left = this.parseMultiplicative();
    while(this.check('op','+')||this.check('op','-')){
      const op = this.advance().value; left = {type:'Binary',op,left,right:this.parseMultiplicative()};
    }
    return left;
  }
  parseMultiplicative(){
    let left = this.parseUnary();
    while(this.check('op','*')||this.check('op','/')||this.check('op','%')){
      const op = this.advance().value; left = {type:'Binary',op,left,right:this.parseUnary()};
    }
    return left;
  }
  parseUnary(){
    if(this.check('op','!')||this.check('op','-')||this.check('op','+')){
      const op = this.advance().value; return {type:'Unary',op,arg:this.parseUnary()};
    }
    if(this.check('op','++')||this.check('op','--')){
      const op = this.advance().value; const arg = this.parseUnary();
      return {type:'UpdatePre',op,arg};
    }
    return this.parsePostfix();
  }
  parsePostfix(){
    let expr = this.parseCallMember();
    if(this.check('op','++')||this.check('op','--')){
      const op = this.advance().value; return {type:'UpdatePost',op,arg:expr};
    }
    return expr;
  }
  parseCallMember(){
    let expr = this.parsePrimary();
    while(true){
      if(this.match('op','(')){
        const args = [];
        if(!this.check('op',')')){ do{ args.push(this.parseExpression()); } while(this.match('op',',')); }
        this.expect('op',')');
        expr = {type:'Call', callee:expr, args};
      } else if(this.match('op','.')){
        const name = this.expect('id').value;
        expr = {type:'Member', object:expr, prop:{type:'Literal',value:name}, computed:false};
      } else if(this.match('op','[')){
        const prop = this.parseExpression();
        this.expect('op',']');
        expr = {type:'Member', object:expr, prop, computed:true};
      } else break;
    }
    return expr;
  }
  parsePrimary(){
    const t = this.peek();
    if(t.type==='num'){ this.advance(); return {type:'Literal', value:t.value}; }
    if(t.type==='str'){ this.advance(); return {type:'Literal', value:t.value}; }
    if(this.match('kw','true')) return {type:'Literal', value:true};
    if(this.match('kw','false')) return {type:'Literal', value:false};
    if(this.match('kw','null')) return {type:'Literal', value:null};
    if(this.match('op','(')){ const e = this.parseExpression(); this.expect('op',')'); return e; }
    if(this.match('op','[')){
      const elems = [];
      if(!this.check('op',']')){ do{ elems.push(this.parseExpression()); } while(this.match('op',',')); }
      this.expect('op',']');
      return {type:'ArrayLit', elems};
    }
    if(t.type==='id'){ this.advance(); return {type:'Identifier', name:t.value}; }
    throw new Error(`Line ${t.line}: unexpected token '${t.value}'`);
  }

  allocHeap(kind, values){
    const id = 'h' + (this.heapId++);
    this.heap[id] = {kind, values, id, alive:true};
    this.allocCount++;
    this.curCells += values.length;
    if(this.curCells > this.peakCells) this.peakCells = this.curCells;
    this.trace.push({op:'alloc', heapId:id, kind, values: values.slice(), size: values.length,
      calls:this.callCount, allocs:this.allocCount, ops:this.opCount, compares:this.compareCount, depth:this.stackDepthNow()});
    return {__ref:id};
  }
  stackDepthNow(){ return this.stack ? this.stack.length : 0; }

  emit(ev){
    this.opCount++;
    ev.calls = this.callCount; ev.allocs = this.allocCount; ev.ops = this.opCount; ev.compares = this.compareCount;
    ev.depth = this.stackDepthNow();
    ev.frames = this.snapshotFrames();
    this.trace.push(ev);
    if(this.trace.length > this.STEP_LIMIT) throw new Error('Step limit exceeded — likely an infinite loop.');
  }

  snapshotFrames(){
    return this.stack.map(f => ({
      name:f.name, id:f.id, line:f.curLine||0,
      vars: Object.fromEntries(Object.entries(f.env).map(([k,v])=>[k, this.display(v)]))
    }));
  }
  display(v){
    if(v && typeof v==='object' && v.__ref) return {ref:v.__ref, preview: this.previewHeap(v.__ref)};
    return v;
  }
  previewHeap(id){
    const h = this.heap[id]; if(!h) return '?';
    return '['+h.values.map(x=> (x&&x.__ref)?('#'+x.__ref):JSON.stringify(x)).join(', ')+']';
  }

  run(functions, topLevel, entryName, args){
    this.functions = functions;
    this.stack = [];
    this.globalEnv = {};
    for(const st of topLevel) this.execStmt(st, this.globalEnv, null);
    if(entryName && functions[entryName]) this.callFunction(entryName, args);
    return this.trace;
  }

  callFunction(name, args){
    const fn = this.functions[name];
    if(!fn) throw new Error(`Function '${name}' not found`);
    const env = {};
    fn.params.forEach((p,i)=>{
      let v = args[i];
      if(Array.isArray(v)) v = this.allocHeap('array', v);
      env[p] = v;
    });
    const frame = {name, id:'c'+(this.callId++), env, curLine:0};
    this.stack.push(frame);
    this.callCount++;
    if(this.stack.length > this.maxDepth) this.maxDepth = this.stack.length;
    this.emit({op:'call', fnName:name, note:`call ${name}(${fn.params.map(p=>p+'='+this.fmt(env[p])).join(', ')})`});
    let result;
    try{ result = this.execBlock(fn.body, env, frame); }
    finally{ this.stack.pop(); }
    this.emit({op:'return', fnName:name, note:`return ${this.fmt(result&&result.value)}`, retVal: this.display(result&&result.value)});
    return result ? result.value : undefined;
  }

  execBlock(block, env, frame){
    for(const st of block.body){
      const r = this.execStmt(st, env, frame);
      if(r && (r.type==='return'||r.type==='break'||r.type==='continue')) return r;
    }
    return null;
  }

  execStmt(st, env, frame){
    if(!st) return null;
    if(frame && st.line) frame.curLine = st.line;
    switch(st.type){
      case 'FunctionDecl': return null;
      case 'VarDecl':
        for(const d of st.decls){
          let v = d.init ? this.evalExpr(d.init, env, frame) : undefined;
          env[d.name] = v;
          this.emit({op:'assign', note:`${d.name} = ${this.fmt(v)}`});
        }
        return null;
      case 'ExprStmt':
        this.evalExpr(st.expr, env, frame);
        return null;
      case 'Block':
        return this.execBlock(st, env, frame);
      case 'If': {
        const c = this.evalExpr(st.cond, env, frame);
        this.emit({op:'branch', note:`if (${this.exprSrc(st.cond)}) → ${c?'true':'false'}`});
        if(c) return this.execStmt(st.then, env, frame);
        else if(st.alt) return this.execStmt(st.alt, env, frame);
        return null;
      }
      case 'For': {
        if(st.init){
          if(st.init.type==='VarDecl') this.execStmt(st.init, env, frame);
          else this.evalExpr(st.init.expr, env, frame);
        }
        let guard = 0;
        while(true){
          if(st.cond){
            const c = this.evalExpr(st.cond, env, frame);
            this.emit({op:'loop-check', note:`for-check: ${this.exprSrc(st.cond)} → ${c?'true':'false'}`});
            if(!c) break;
          }
          const r = this.execStmt(st.body, env, frame);
          if(r && r.type==='break') break;
          if(r && r.type==='return') return r;
          if(st.update) this.evalExpr(st.update, env, frame);
          if(++guard > 100000) throw new Error('Loop guard triggered — likely an infinite loop.');
        }
        return null;
      }
      case 'While': {
        let guard = 0;
        while(true){
          const c = this.evalExpr(st.cond, env, frame);
          this.emit({op:'loop-check', note:`while-check: ${this.exprSrc(st.cond)} → ${c?'true':'false'}`});
          if(!c) break;
          const r = this.execStmt(st.body, env, frame);
          if(r && r.type==='break') break;
          if(r && r.type==='return') return r;
          if(++guard > 100000) throw new Error('Loop guard triggered — likely an infinite loop.');
        }
        return null;
      }
      case 'Return': {
        const v = st.value ? this.evalExpr(st.value, env, frame) : undefined;
        return {type:'return', value:v};
      }
      case 'Break': return {type:'break'};
      case 'Continue': return {type:'continue'};
      default: return null;
    }
  }

  exprSrc(e){
    if(!e) return '';
    switch(e.type){
      case 'Literal': return JSON.stringify(e.value);
      case 'Identifier': return e.name;
      case 'Binary': return `${this.exprSrc(e.left)} ${e.op} ${this.exprSrc(e.right)}`;
      case 'Logical': return `${this.exprSrc(e.left)} ${e.op} ${this.exprSrc(e.right)}`;
      case 'Unary': return `${e.op}${this.exprSrc(e.arg)}`;
      case 'Member': return e.computed? `${this.exprSrc(e.object)}[${this.exprSrc(e.prop)}]` : `${this.exprSrc(e.object)}.${e.prop.value}`;
      case 'Call': return `${this.exprSrc(e.callee)}(${e.args.map(a=>this.exprSrc(a)).join(',')})`;
      default: return '';
    }
  }
  fmt(v){
    const d = this.display(v);
    if(d && typeof d==='object' && d.ref) return d.preview;
    return JSON.stringify(d);
  }
  resolveRef(v){ if(v && typeof v==='object' && v.__ref) return this.heap[v.__ref]; return null; }

  evalExpr(e, env, frame){
    switch(e.type){
      case 'Literal': return e.value;
      case 'Identifier': {
        if(e.name in env) return env[e.name];
        if(e.name in this.globalEnv) return this.globalEnv[e.name];
        if(e.name === 'Math') return '__MATH__';
        throw new Error(`Reference error: ${e.name} is not defined`);
      }
      case 'ArrayLit': {
        const vals = e.elems.map(el => this.evalExpr(el, env, frame));
        return this.allocHeap('array', vals);
      }
      case 'Member': {
        const objVal = this.evalExpr(e.object, env, frame);
        const key = e.computed ? this.evalExpr(e.prop, env, frame) : e.prop.value;
        if(objVal === '__MATH__'){
          const fns = {max:Math.max, min:Math.min, floor:Math.floor, ceil:Math.ceil, abs:Math.abs, round:Math.round};
          return fns[key];
        }
        const h = this.resolveRef(objVal);
        if(h){
          if(key==='length') return h.values.length;
          this.emit({op:'access', note:`read arr[${key}]`, heapId:h.id, cellIndex:key});
          return h.values[key];
        }
        return undefined;
      }
      case 'Call': {
        if(e.callee.type==='Member'){
          const objVal = this.evalExpr(e.callee.object, env, frame);
          const method = e.callee.prop.value;
          if(objVal==='__MATH__'){
            const fns = {max:Math.max, min:Math.min, floor:Math.floor, ceil:Math.ceil, abs:Math.abs, round:Math.round};
            const args = e.args.map(a=>this.evalExpr(a, env, frame));
            this.emit({op:'op', note:`Math.${method}(${args.join(',')})`});
            return fns[method](...args);
          }
          const h = this.resolveRef(objVal);
          if(h){
            const args = e.args.map(a=>this.evalExpr(a, env, frame));
            if(method==='push'){
              h.values.push(...args); this.curCells += args.length;
              if(this.curCells>this.peakCells) this.peakCells=this.curCells;
              this.emit({op:'mutate', note:`arr.push(${args.map(a=>JSON.stringify(a)).join(',')})`, heapId:h.id, values:h.values.slice()});
              return h.values.length;
            }
            if(method==='pop'){
              const v = h.values.pop(); this.curCells -= 1;
              this.emit({op:'mutate', note:`arr.pop() → ${JSON.stringify(v)}`, heapId:h.id, values:h.values.slice()});
              return v;
            }
            if(method==='slice'){
              const res = h.values.slice(...args);
              this.emit({op:'alloc-op', note:'slice (new array)'});
              return this.allocHeap('array', res.map(x=>x));
            }
          }
          throw new Error(`Method '${method}' not supported`);
        }
        if(e.callee.type==='Identifier'){
          const name = e.callee.name;
          const args = e.args.map(a=>this.evalExpr(a, env, frame));
          if(!this.functions[name]) throw new Error(`Function '${name}' is not defined`);
          if(this.stack.length > 400) throw new Error('Max call-stack depth exceeded (infinite recursion?)');
          return this.callFunction(name, args);
        }
        throw new Error('Unsupported call target');
      }
      case 'Unary': {
        const v = this.evalExpr(e.arg, env, frame);
        this.emit({op:'op', note:`unary ${e.op}`});
        if(e.op==='!') return !v;
        if(e.op==='-') return -v;
        return v;
      }
      case 'UpdatePre': case 'UpdatePost': {
        const old = this.evalExpr(e.arg, env, frame);
        const nv = e.op==='++' ? old+1 : old-1;
        this.assignTo(e.arg, nv, env, frame);
        this.emit({op:'op', note:`${this.exprSrc(e.arg)}${e.op}`});
        return e.type==='UpdatePre' ? nv : old;
      }
      case 'Binary': {
        const l = this.evalExpr(e.left, env, frame);
        const r = this.evalExpr(e.right, env, frame);
        const isCompare = ['<','>','<=','>=','==','===','!=','!=='].includes(e.op);
        if(isCompare) this.compareCount++;
        this.emit({op: isCompare ? 'compare':'op', note:`${this.fmt(l)} ${e.op} ${this.fmt(r)}`});
        switch(e.op){
          case '+': return l+r; case '-': return l-r; case '*': return l*r;
          case '/': return l/r; case '%': return l%r;
          case '==': return l==r; case '!=': return l!=r;
          case '===': return l===r; case '!==': return l!==r;
          case '<': return l<r; case '>': return l>r; case '<=': return l<=r; case '>=': return l>=r;
        }
        return null;
      }
      case 'Logical': {
        const l = this.evalExpr(e.left, env, frame);
        if(e.op==='&&') return l ? this.evalExpr(e.right, env, frame) : l;
        return l ? l : this.evalExpr(e.right, env, frame);
      }
      case 'Assign': {
        let v;
        if(e.op==='='){ v = this.evalExpr(e.value, env, frame); }
        else {
          const cur = this.evalExpr(e.target, env, frame);
          const rhs = this.evalExpr(e.value, env, frame);
          v = e.op==='+='?cur+rhs : e.op==='-='?cur-rhs : e.op==='*='?cur*rhs : cur/rhs;
        }
        this.assignTo(e.target, v, env, frame);
        this.emit({op:'assign', note:`${this.exprSrc(e.target)} = ${this.fmt(v)}`});
        return v;
      }
      default: throw new Error('Unknown expr '+e.type);
    }
  }

  assignTo(target, v, env, frame){
    if(target.type==='Identifier'){
      if(target.name in env) env[target.name] = v;
      else this.globalEnv[target.name] = v;
      return;
    }
    if(target.type==='Member'){
      const objVal = this.evalExpr(target.object, env, frame);
      const key = target.computed ? this.evalExpr(target.prop, env, frame) : target.prop.value;
      const h = this.resolveRef(objVal);
      if(h){
        const wasNew = key >= h.values.length;
        h.values[key] = v;
        if(wasNew){ this.curCells++; if(this.curCells>this.peakCells) this.peakCells=this.curCells; }
        this.emit({op:'write', note:`write arr[${key}] = ${this.fmt(v)}`, heapId:h.id, cellIndex:key, values:h.values.slice()});
      }
      return;
    }
    throw new Error('Invalid assignment target');
  }
}

/* ============================================================
   PRESETS — search & sort only
   ============================================================ */

const PRESETS = {
  'Linear search': {
    type:'search',
    array:'4, 8, 15, 16, 23, 42',
    target:'23',
    code: `function linearSearch(arr, target) {
  for (let i = 0; i < arr.length; i++) {
    if (arr[i] === target) {
      return i;
    }
  }
  return -1;
}`
  },
  'Binary search': {
    type:'search',
    array:'1, 3, 5, 7, 9, 11, 13, 15',
    target:'11',
    code: `function binarySearch(arr, target) {
  let lo = 0;
  let hi = arr.length - 1;
  while (lo <= hi) {
    let mid = Math.floor((lo + hi) / 2);
    if (arr[mid] === target) {
      return mid;
    } else if (arr[mid] < target) {
      lo = mid + 1;
    } else {
      hi = mid - 1;
    }
  }
  return -1;
}`
  },
  'Bubble sort': {
    type:'sort',
    array:'5, 3, 8, 1, 9, 2',
    code: `function bubbleSort(arr) {
  let n = arr.length;
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n - i - 1; j++) {
      if (arr[j] > arr[j + 1]) {
        let temp = arr[j];
        arr[j] = arr[j + 1];
        arr[j + 1] = temp;
      }
    }
  }
  return arr;
}`
  },
  'Selection sort': {
    type:'sort',
    array:'6, 2, 7, 1, 9, 4',
    code: `function selectionSort(arr) {
  let n = arr.length;
  for (let i = 0; i < n; i++) {
    let minIdx = i;
    for (let j = i + 1; j < n; j++) {
      if (arr[j] < arr[minIdx]) {
        minIdx = j;
      }
    }
    let temp = arr[i];
    arr[i] = arr[minIdx];
    arr[minIdx] = temp;
  }
  return arr;
}`
  },
  'Insertion sort': {
    type:'sort',
    array:'9, 5, 1, 4, 3, 8',
    code: `function insertionSort(arr) {
  for (let i = 1; i < arr.length; i++) {
    let key = arr[i];
    let j = i - 1;
    while (j >= 0 && arr[j] > key) {
      arr[j + 1] = arr[j];
      j = j - 1;
    }
    arr[j + 1] = key;
  }
  return arr;
}`
  },
  'Merge sort (recursive)': {
    type:'sort',
    array:'8, 3, 7, 4, 2, 6, 1',
    code: `function mergeSort(arr) {
  if (arr.length <= 1) {
    return arr;
  }
  let mid = Math.floor(arr.length / 2);
  let left = arr.slice(0, mid);
  let right = arr.slice(mid, arr.length);
  left = mergeSort(left);
  right = mergeSort(right);
  let result = [];
  let i = 0;
  let j = 0;
  while (i < left.length && j < right.length) {
    if (left[i] <= right[j]) {
      result.push(left[i]);
      i = i + 1;
    } else {
      result.push(right[j]);
      j = j + 1;
    }
  }
  while (i < left.length) {
    result.push(left[i]);
    i = i + 1;
  }
  while (j < right.length) {
    result.push(right[j]);
    j = j + 1;
  }
  return result;
}`
  }
};

/* ============================================================
   INPUT PARSING (fixed: forgiving of brackets/spacing, numeric-safe)
   ============================================================ */

function parseArrayInput(str){
  if(str == null) return null;
  str = str.trim();
  if(!str) return null;
  const stripped = str.replace(/^\[/, '').replace(/\]$/, '');
  const parts = stripped.split(',').map(s => s.trim()).filter(s => s.length > 0);
  if(parts.length === 0) return null;
  return parts.map(p => {
    const cleaned = p.replace(/^["']|["']$/g, '');
    const n = Number(cleaned);
    return (cleaned !== '' && !isNaN(n)) ? n : cleaned;
  });
}

function parseTargetInput(str, sampleArray){
  if(str == null) return undefined;
  str = str.trim();
  if(!str) return undefined;
  const cleaned = str.replace(/^["']|["']$/g, '');
  const n = Number(cleaned);
  if(cleaned !== '' && !isNaN(n)) return n;
  return cleaned;
}

/* ============================================================
   UI / APP LOGIC
   ============================================================ */

const el = id => document.getElementById(id);
const codeEl = el('code');
const errBox = el('errBox');
const algoSelect = el('algoSelect');
const fnSelect = el('fnSelect');
const fnPickerGroup = el('fnPickerGroup');
const arrayInput = el('arrayInput');
const targetInput = el('targetInput');
const targetGroup = el('targetGroup');

let interpreter = null;
let trace = [];
let cursor = -1;
let playing = false;
let playTimer = null;

function buildAlgoOptions(){
  Object.keys(PRESETS).forEach(name => {
    const opt = document.createElement('option');
    opt.value = name; opt.textContent = name;
    algoSelect.appendChild(opt);
  });
}

function loadPreset(name){
  const p = PRESETS[name];
  if(!p) return;
  codeEl.value = p.code;
  arrayInput.value = p.array;
  targetInput.value = p.target || '';
  targetGroup.style.display = p.type === 'search' ? '' : 'none';
  populateFnSelect();
}

function populateFnSelect(){
  errBox.style.display = 'none';
  const tmp = new DSAInterpreter();
  let fns;
  try{ fns = tmp.parse(codeEl.value); }
  catch(err){ fnSelect.innerHTML=''; fnPickerGroup.style.display='none'; return; }
  const names = Object.keys(fns);
  fnSelect.innerHTML = '';
  names.forEach(n => {
    const opt = document.createElement('option');
    opt.value = n; opt.textContent = n + '()';
    fnSelect.appendChild(opt);
  });
  fnPickerGroup.style.display = names.length > 1 ? '' : 'none';
  if(names.length){
    // default to a function whose name matches the currently selected preset's expected shape,
    // otherwise the last declared function (common convention: helpers first, main fn last)
    fnSelect.value = names[names.length - 1];
  }
}

function run(){
  errBox.style.display = 'none';
  stopPlayback();

  const src = codeEl.value;
  const interp = new DSAInterpreter();
  let fns;
  try{
    fns = interp.parse(src);
  } catch(err){
    showError('Could not parse the code: ' + err.message);
    return;
  }
  const fnNames = Object.keys(fns);
  if(fnNames.length === 0){
    showError('No function found. Define one with: function name(arr) { ... }');
    return;
  }

  let entry = fnSelect.value && fns[fnSelect.value] ? fnSelect.value : fnNames[fnNames.length - 1];

  const arr = parseArrayInput(arrayInput.value);
  if(!arr){
    showError('Enter a valid array, e.g. 5, 3, 8, 1, 9');
    return;
  }
  const target = parseTargetInput(targetInput.value);

  const fn = fns[entry];
  const args = [arr];
  if(fn.params.length > 1) args.push(target);

  try{
    interp.run(fns, interp.topLevel, entry, args);
  } catch(err){
    if(interp.trace.length === 0){
      showError('Runtime error: ' + err.message);
      return;
    }
    interp.trace.push({op:'error', note:'Halted: ' + err.message, calls:interp.callCount, allocs:interp.allocCount,
      ops:interp.opCount, compares:interp.compareCount, depth:interp.stackDepthNow(), frames:interp.snapshotFrames()});
  }

  interpreter = interp;
  trace = interp.trace;
  cursor = -1;
  setStatus(trace.length ? 'paused' : 'idle');
  updateCounters();
  renderStepViews();
  computeComplexity();
}

function showError(msg){
  errBox.textContent = msg;
  errBox.style.display = 'block';
  setStatus('error');
}

function computeComplexity(){
  if(!interpreter) return;
  el('cxTime').textContent = interpreter.opCount;
  el('cxSpace').textContent = interpreter.peakCells;
  el('cxCompares').textContent = interpreter.compareCount;
  el('cxSteps').textContent = trace.length;
}

/* ---------- stepping ---------- */
function stepForward(){
  if(cursor >= trace.length - 1){ pausePlayback(); setStatus('done'); return false; }
  cursor++;
  renderStepViews();
  updateCounters();
  return true;
}
function stepBack(){
  if(cursor <= -1) return;
  cursor--;
  renderStepViews();
  updateCounters();
}
function resetToStart(){
  stopPlayback();
  cursor = -1;
  renderStepViews();
  updateCounters();
  setStatus(trace.length ? 'paused' : 'idle');
}
function jumpToEnd(){
  stopPlayback();
  cursor = trace.length - 1;
  renderStepViews();
  updateCounters();
  setStatus('done');
}

function updateCounters(){
  el('stepCounter').textContent = `step ${cursor+1} / ${trace.length}`;
  const pct = trace.length ? ((cursor+1)/trace.length*100) : 0;
  el('progressFill').style.width = pct + '%';
  const ev = trace[cursor];
  el('curOp').textContent = ev ? (ev.note || ev.op) : '–';
  el('curLine').textContent = ev && ev.frames && ev.frames.length ? (ev.frames[ev.frames.length-1].line || '–') : '–';
  el('mOps').textContent = ev ? ev.ops : 0;
}

/* ---------- rendering ---------- */
function renderStepViews(){
  const arrayView = el('arrayView');
  const stackView = el('stackView');

  if(cursor < 0){
    arrayView.innerHTML = '<div class="empty-hint">Press play or step forward to begin.</div>';
    stackView.innerHTML = '<div class="empty-hint">Function calls and their local variables appear here.</div>';
    el('arrTag').textContent = '–';
    el('stackTag').textContent = 'depth 0';
    return;
  }

  const ev = trace[cursor];
  const frames = ev.frames || [];
  el('stackTag').textContent = `depth ${frames.length}`;

  // reconstruct heap state up to cursor
  const heapState = {};
  const heapOrder = [];
  for(let i=0;i<=cursor;i++){
    const e = trace[i];
    if(e.op==='alloc'){ heapState[e.heapId] = {kind:e.kind, values:e.values.slice(), lastTouched:i, touchIdx:null}; heapOrder.push(e.heapId); }
    if((e.op==='mutate'||e.op==='write') && e.heapId && heapState[e.heapId]){
      if(e.values) heapState[e.heapId].values = e.values.slice();
      heapState[e.heapId].lastTouched = i;
      heapState[e.heapId].touchIdx = e.cellIndex !== undefined ? e.cellIndex : null;
      heapState[e.heapId].kindOfTouch = e.op;
    }
    if(e.op==='access' && e.heapId && heapState[e.heapId]){
      heapState[e.heapId].lastTouched = i;
      heapState[e.heapId].touchIdx = e.cellIndex;
      heapState[e.heapId].kindOfTouch = 'access';
    }
  }

  // main array = first allocated heap block (the one passed into the entry function)
  const mainId = heapOrder[0];
  const mainArr = mainId ? heapState[mainId] : null;

  if(!mainArr){
    arrayView.innerHTML = '<div class="empty-hint">No array allocated yet.</div>';
    el('arrTag').textContent = '–';
  } else {
    // gather pointer variables: numeric locals in any live frame that fall within array bounds
    const pointersByIndex = {};
    frames.forEach(f => {
      Object.entries(f.vars).forEach(([k,v]) => {
        if(typeof v === 'number' && Number.isInteger(v) && v >= 0 && v < mainArr.values.length){
          if(!pointersByIndex[v]) pointersByIndex[v] = [];
          if(!pointersByIndex[v].includes(k)) pointersByIndex[v].push(k);
        }
      });
    });

    const nums = mainArr.values.filter(v => typeof v === 'number');
    const max = nums.length ? Math.max(...nums, 1) : 1;
    const min = nums.length ? Math.min(...nums, 0) : 0;
    const range = (max - min) || 1;

    arrayView.innerHTML = '';
    mainArr.values.forEach((v, idx) => {
      const col = document.createElement('div');
      col.className = 'bar-col';
      const isTouched = String(idx) === String(mainArr.touchIdx) && mainArr.lastTouched === cursor;
      const barCls = ['bar'];
      if(isTouched){
        if(mainArr.kindOfTouch === 'access') barCls.push('compare');
        else barCls.push('write');
      }
      const heightPct = typeof v === 'number' ? (20 + ((v-min)/range) * 70) : 40;
      const bar = document.createElement('div');
      bar.className = barCls.join(' ');
      bar.style.height = heightPct + 'px';
      bar.textContent = String(v);

      const idxLabel = document.createElement('div');
      idxLabel.className = 'bar-idx';
      idxLabel.textContent = idx;

      const ptrSlot = document.createElement('div');
      ptrSlot.className = 'pointer-slot';
      const ptrs = pointersByIndex[idx] || [];
      ptrs.slice(0,2).forEach((name, i2) => {
        const chip = document.createElement('span');
        chip.className = 'pointer-chip' + (i2===1 ? ' p2':'');
        chip.textContent = name;
        ptrSlot.appendChild(chip);
      });

      col.appendChild(bar);
      col.appendChild(idxLabel);
      col.appendChild(ptrSlot);
      arrayView.appendChild(col);
    });
    el('arrTag').textContent = `${mainArr.values.length} elements`;
  }

  // call stack
  if(frames.length === 0){
    stackView.innerHTML = '<div class="empty-hint">Call stack empty (finished, or not started).</div>';
  } else {
    stackView.innerHTML = '';
    for(let i=frames.length-1;i>=0;i--){
      const f = frames[i];
      const div = document.createElement('div');
      div.className = 'frame' + (i===frames.length-1 ? ' active':'');
      const varsHtml = Object.entries(f.vars).map(([k,v])=>{
        const isRef = v && typeof v==='object' && v.ref;
        const shown = isRef ? v.preview : JSON.stringify(v);
        return `<div class="var-row"><span class="var-name">${k}</span><span class="var-val ${isRef?'ref':''}">${escapeHtml(shown)}</span></div>`;
      }).join('');
      div.innerHTML = `
        <div class="frame-head">
          <span class="frame-name">${escapeHtml(f.name)}()</span>
          <span class="frame-depth">frame ${i+1}/${frames.length}</span>
        </div>
        <div class="frame-vars">${varsHtml || '<div class="var-row"><span class="var-name" style="color:var(--mute)">no locals yet</span></div>'}</div>
        <div class="frame-line">line ${f.line||'–'} · ${escapeHtml(ev.note||ev.op)}</div>
      `;
      stackView.appendChild(div);
    }
  }
}

function escapeHtml(s){
  return String(s).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
}

/* ---------- playback ---------- */
function speedToDelay(v){
  const map = {1:1400,2:1000,3:750,4:550,5:400,6:300,7:200,8:120,9:70,10:30};
  return map[v] || 400;
}
function startPlayback(){
  if(!trace.length) return;
  if(cursor >= trace.length - 1) cursor = -1;
  playing = true;
  setStatus('running');
  el('btnPlay').textContent = '⏸';
  tick();
}
function tick(){
  if(!playing) return;
  const ok = stepForward();
  if(!ok){ pausePlayback(); return; }
  playTimer = setTimeout(tick, speedToDelay(+el('speedSlider').value));
}
function pausePlayback(){
  playing = false;
  el('btnPlay').textContent = '▶';
  clearTimeout(playTimer);
  if(cursor < trace.length - 1 && cursor > -1) setStatus('paused');
}
function stopPlayback(){
  playing = false;
  clearTimeout(playTimer);
  el('btnPlay').textContent = '▶';
}
function setStatus(s){
  const pill = el('statusPill');
  pill.className = 'status-pill ' + s;
  pill.textContent = s;
}

/* ---------- wire up ---------- */
buildAlgoOptions();
algoSelect.onchange = () => loadPreset(algoSelect.value);
codeEl.addEventListener('input', populateFnSelect);
el('runBtn').onclick = run;
el('btnPlay').onclick = () => playing ? pausePlayback() : startPlayback();
el('btnStepFwd').onclick = () => { stopPlayback(); stepForward(); setStatus(cursor>=trace.length-1?'done':'paused'); };
el('btnStepBack').onclick = () => { stopPlayback(); stepBack(); setStatus('paused'); };
el('btnReset').onclick = resetToStart;
el('btnEnd').onclick = jumpToEnd;
el('speedSlider').oninput = () => {
  const v = +el('speedSlider').value;
  el('speedLabel').textContent = (v/5).toFixed(1) + '×';
};

algoSelect.value = 'Binary search';
loadPreset('Binary search');
run();
