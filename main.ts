// Tiny spreadsheet: SPEC.md v1 formulas, /input -> /output.
import * as fs from 'node:fs'
const {MAKEFUN_INPUT_DIR:IN='/input',MAKEFUN_OUTPUT_DIR:OU='/output'}=process.env
const E=(c)=>({e:c}), e=(v)=>!!v&&typeof v==='object', IA=Array.isArray
const D=E('#DIV/0!'), V=E('#VALUE!'), R=E('#REF!'), NM=E('#NAME?'), NA=E('#N/A'), NU=E('#NUM!'), CI=E('#CIRC!')
function N(v){
if(e(v))throw v
if(v===null)return 0
if(typeof v==='number')return v
if(typeof v==='boolean')return v?1:0
const m=/^([+-]?)(\d+(?:\.\d*)?|\.\d+)([eE][+-]?\d+)?\s*(%)?$/.exec(v.trim())
if(!m)throw V
return Number(m[1]+m[2]+(m[3]||''))/(m[4]?100:1)
}
function T(v){
if(e(v))throw v
if(v===null)return ''
if(typeof v==='string')return v
if(typeof v==='boolean')return v?'TRUE':'FALSE'
return ''+Number(v.toPrecision(15))
}
function B(v){
if(e(v))throw v
if(v===null)return false
if(typeof v==='boolean')return v
if(typeof v==='number')return v!==0
const t=v.toLowerCase()
if(t!=='true'&&t!=='false')throw V
return t==='true'
}
function C(a,b){
if(e(a))throw a
if(e(b))throw b
if(a===null&&b===null)return 0
const z=(v)=>typeof v==='number'?0:typeof v==='string'?'':false
if(a===null)a=z(b)
if(b===null)b=z(a)
const rk=(v)=>typeof v==='number'?0:typeof v==='string'?1:2, ra=rk(a), rb=rk(b)
if(ra!==rb)return ra<rb?-1:1
if(ra===0)return a<b?-1:a>b?1:0
if(ra===1){const x=a.toLowerCase(),y=b.toLowerCase(); return x<y?-1:x>y?1:0}
return a===b?0:a?1:-1
}
const DAY=864e5, EP0=-22091616e5
const {min,max,pow,trunc,floor,sign,abs}=Math
function run(tx){
const M={}, od=[], Fs={}, su={}
for(const line of tx.split('\n')){
if(!line)continue
const t=line.indexOf('\t'), ref=line.slice(0,t), raw=line.slice(t+1)
const key=+ref.slice(1)*32+ref.charCodeAt(0)-64
const cl=raw[0]=='='?[key,ref,raw.slice(1),1]:raw[0]=="'"?[key,ref,raw.slice(1),0]:raw=='TRUE'||raw=='FALSE'?[key,ref,raw=='TRUE',0]:/^-?\d+(\.\d+)?$/.test(raw)?[key,ref,Number(raw),0]:[key,ref,raw,0]
M[key]=cl; od.push(cl)
if(cl[3])Fs[key]=1
}
let S='', i=0, dy=0, rf=new Set()
const w=()=>{while(S[i]==' ')i++}
const RE=/^\$?([A-Z])\$?([0-9]+)$/
function wd(){
const m=/^[A-Za-z0-9$]+/.exec(S.slice(i))
i+=m[0].length
return m[0].toUpperCase()
}
function u(x){
if(dy)return null
if(IA(x))return x[2]==1&&x[3]==1?cv(x[1]*32+x[0]):V
return x
}
function ap(d,o,l,r){
l=u(l); r=u(r)
if(d===1)return T(l)+T(r)
if(d===0){const c=C(l,r); return o=='='?c===0:o=='<>'?c!==0:o=='<'?c<0:o=='>'?c>0:o=='<='?c<=0:c>=0}
const a=N(l), b=N(r)
let v
if(o=='+')v=a+b; else if(o=='-')v=a-b; else if(o=='*')v=a*b
else if(o=='/'){if(b===0)return D; v=a/b}
else{if(a===0&&b===0)return NU; if(a===0&&b<0)return D; v=pow(a,b); if(v!==v)return NU}
return f(v)
}
const f=(v)=>isFinite(v)?v:NU
const OPS=[['<>','<=','>=','=','<','>'],['&'],['+','-'],['*','/'],['^']]
function lvl(d){
const sub=()=>d===4?un():lvl(d+1)
let l=sub()
for(;;){
w()
const o=OPS[d].find((o)=>S.startsWith(o,i))
if(!o)return l
i+=o.length
l=ap(d,o,l,sub())
}
}
const ex=()=>lvl(0)
const rp=()=>{w(); if(S[i]==')')i++}
function un(){
w()
let ng=0
while(S[i]=='-'||S[i]=='+'){ng^=S[i]=='-'; i++; w()}
let x=prim()
w()
while(S[i]=='%'){i++; x=N(u(x))/100; w()}
if(ng){const n=N(u(x)); return n===0?0:-n}
return x
}
function prim(){
w()
const ch=S[i]
if(ch=='('){i++; const x=ex(); rp(); return x}
if(ch=='"'){
const m=/^"((?:[^"]|"")*)"/.exec(S.slice(i))
i+=m[0].length
return m[1].replace(/""/g,'"')
}
if(ch>='0'&&ch<='9'){
const m=/^[0-9.]+/.exec(S.slice(i))
i+=m[0].length
return Number(m[0])
}
const up=wd()
const rm=RE.exec(up)
if(rm){
const c=rm[1].charCodeAt(0)-64, r=+rm[2]
w()
if(S[i]==':'){
i++; w()
const rm2=RE.exec(wd())
const c2=rm2[1].charCodeAt(0)-64, r2=+rm2[2]
if(dy)for(let rr=min(r,r2);rr<=max(r,r2);rr++)
for(let cc=min(c,c2);cc<=max(c,c2);cc++)rf.add(rr*32+cc)
return[min(c,c2),min(r,r2),abs(c2-c)+1,abs(r2-r)+1]
}
if(dy)rf.add(r*32+c)
return[c,r,1,1]
}
if(up=='TRUE'||up=='FALSE')return up=='TRUE'
w()
if(S[i]=='('){
i++
if(up=='IF'&&!dy)return ifc()
const a=[]
w()
if(S[i]!=')'){
a.push(ex())
for(;;){w(); if(S[i]==','){i++; a.push(ex())}else break}
}
rp()
if(dy)return null
return FN[up]?FN[up](a):NM
}
return NM
}
function ifc(){
let cvv, bb=null, bad=false
try{cvv=u(ex()); bb=B(cvv)}catch(err){cvv=err; bad=true}
const take=bb, a=[cvv]
let cnt=1
w()
if(S[i]!=')'){
i++
for(;;){
cnt++
const use=(cnt===2&&take)||(cnt===3&&!take&&bb!==null)
if(!use)dy++
a.push(ex())
if(!use)dy--
w()
if(S[i]==','){i++; continue}
break
}
}
rp()
if(cnt!==2&&cnt!==3)return V
if(bad)return cvv
return take?a[1]:cnt===3?a[2]:false
}
for(const cl of od)if(cl[3]){
S=cl[2]; i=0; dy=1; rf.clear(); ex(); dy=0
su[cl[0]]=[...rf].filter((k)=>Fs[k])
}
const cy={}
for(const k in Fs){
const sn={}, st=[...su[k]]
while(st.length){
const x=st.pop()
if(x===+k){cy[k]=1; break}
if(sn[x])continue
sn[x]=1
st.push(...(su[x]||[]))
}
}
const me={}
function cv(k){
if(cy[k])return CI
if(k in me)return me[k]
const cl=M[k]
let v=null
if(cl){
if(cl[3]){const sS=S,sI=i; S=cl[2]; i=0; try{v=u(ex())}catch(err){v=err} S=sS; i=sI}
else v=cl[2]
}
me[k]=v
return v
}
function tv(q){
const vs=[]
for(let j=0;j<q[2]*q[3];j++)vs.push(cv((q[1]+((j/q[2])|0))*32+q[0]+j%q[2]))
return vs
}
const J=(a,k)=>trunc(N(u(a[k])))
function ag(a,md){
const vs=[]
for(const g of a){
if(IA(g)){for(const v of tv(g)){if(e(v))return v; if(typeof v==='number')vs.push(v)}}
else vs.push(N(g))
}
let s=0; for(const v of vs)s+=v
return md===0?f(s):md===1?(vs.length?f(s/vs.length):D):vs.length?(md===2?min(...vs):max(...vs)):0
}
function lk(val,L,tp){
let last=-1
for(let i=0;i<L.length;i++){
const v=L[i]
if(v===null||e(v)||typeof v!==typeof val)continue
const c=C(v,val)
if(tp===0){if(c===0)return i}
else if(tp===1?c<=0:c>=0)last=i; else break
}
return last
}
const LV=(a)=>{const val=u(a[0]); if(e(val))throw val; if(val===null)throw NA; return val}
const RQ=(a,k)=>{const q=a[k]; if(!IA(q))throw V; return q}
function lr(a,lf){
if(a.length<1||a.length>2)return V
const v=u(a[0]); if(e(v))return v
const s=T(v)
let n=1
if(a.length===2)n=J(a,1)
if(n<0)return V
return lf?s.slice(0,n):s.slice(max(0,s.length-n))
}
function ym(a,pt){
if(a.length!==1)return V
const n=N(u(a[0])), s=floor(n)
if(s<61||s>2958465)return NU
const d=new Date(EP0+s*DAY)
return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][pt]
}
const FN={
SUM:(a)=>ag(a,0),AVERAGE:(a)=>ag(a,1),MIN:(a)=>ag(a,2),MAX:(a)=>ag(a,3),
COUNT:(a)=>{
let n=0
for(const g of a){
if(IA(g)){for(const v of tv(g))if(typeof v==='number')n++}
else if(!e(g)){
if(typeof g==='number'||typeof g==='boolean')n++
else if(typeof g==='string'){try{N(g); n++}catch{}}
}
}
return n
},
CONCAT:(a)=>{
let out=''
for(const g of a){
if(IA(g)){for(const v of tv(g)){if(e(v))return v; out+=T(v)}}
else out+=T(g)
}
return out
},
VLOOKUP:(a)=>{
if(a.length<3||a.length>4)return V
const val=LV(a), q=RQ(a,1), col=J(a,2)
let ap=true
if(a.length===4)ap=B(u(a[3]))
if(col<1)return V
if(col>q[2])return R
const vs=tv(q), fc=vs.filter((v,j)=>j%q[2]===0)
const pos=lk(val,fc,ap?1:0)
return pos<0?NA:vs[pos*q[2]+col-1]
},
MATCH:(a)=>{
if(a.length<2||a.length>3)return V
const val=LV(a), q=RQ(a,1)
let tp=1
if(a.length===3)tp=sign(J(a,2))
if(q[2]>1&&q[3]>1)return NA
const pos=lk(val,tv(q),tp)
return pos<0?NA:pos+1
},
INDEX:(a)=>{
if(a.length<2||a.length>3)return V
const q=RQ(a,0), vs=tv(q)
let row=J(a,1), col=1
if(a.length===3)col=J(a,2)
else if(q[3]===1&&q[2]>1){col=row; row=1}
if(row<1||col<1)return V
if(row>q[3]||col>q[2])return R
return vs[(row-1)*q[2]+col-1]
},
LEN:(a)=>{if(a.length!==1)return V; return T(u(a[0])).length},
LEFT:(a)=>lr(a,1),RIGHT:(a)=>lr(a,0),
DATE:(a)=>{
if(a.length!==3)return V
const y=J(a,0), m=J(a,1), d=J(a,2)
if(y<1900||y>9999)return NU
const s=(Date.UTC(y,m-1,d)-EP0)/DAY
return s<61||s>2958465?NU:s
},
YEAR:(a)=>ym(a,0),MONTH:(a)=>ym(a,1),DAY:(a)=>ym(a,2),
}
let out=''
for(const cl of od)if(cl[3]){const v=cv(cl[0]); out+=cl[1]+'\t'+(e(v)?v.e:v===null?'0':typeof v==='boolean'?(v?'TRUE':'FALSE'):typeof v==='string'?JSON.stringify(v):''+v)+'\n'}
return out
}
for(const id of fs.readdirSync(IN)){
fs.mkdirSync(OU+'/'+id,{recursive:true})
fs.writeFileSync(OU+'/'+id+'/values.txt',run(fs.readFileSync(IN+'/'+id+'/workbook.txt','utf8')))
}
