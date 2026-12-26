from pathlib import Path
import hashlib,json
Q=Path("lts-research-recovery/20261226-deeper-v842-kernel-tapes")
src=(Q/"encode-checked-order-tapes.cpp").read_text().replace("int tag(int i){return min(i,7);}","int tag(int i){return i;}")
src=src[:src.index("void build(")]+r'''
struct Next {
 int label=0,open=42;
 set<vector<int>> unique;
 array<Order,15> adj{};
 array<bool,15> live{};
};
Next find_next(const Matrix&W,const Order&o,int n,int label,S&s){
 Next q;q.label=label;q.open=0;
 for(int i=1;i<=n;++i){
   q.adj[i]=insert_at(o,n,i,label);++s.tests;
   auto p=witness(W,q.adj[i],n+1);
   if(!p){q.live[i]=true;++q.open;continue;}
   auto a=find(p->begin(),p->end(),i);
   if(a==p->end())throw runtime_error("witness misses appended vertex");
   rotate(p->begin(),a,p->end());p->erase(p->begin());
   for(int&j:*p){assert(j!=i);j-=j>i;}
   assert(hit(W,q.adj[i],i,*p));
   q.unique.insert(*p);
 }
 return q;
}
void build(const Matrix&W,const Order&o,int n,unsigned todo,string&t,S&s,int mode,bool prefixKnown=false){
 if(!prefixKnown){
  ++s.tests;
  if(auto p=witness(W,o,n)){numeral(t,0);write_path(t,*p);++s.cuts;return;}
 }
 if(!todo)throw runtime_error("unclosed full angular order in exact on-demand replay");
 assert(n>=8&&n<14);
 Next q;
 for(int x=6;x>=1;--x)if(todo&(1u<<x)){
   Next a=find_next(W,o,n,x,s);
   if(a.open<q.open||(a.open==q.open&&a.unique.size()<q.unique.size()))q=move(a);
   if(mode==0||q.open==0)break;
 }
 assert(q.label>=1&&q.label<=6);
 vector<vector<int>> compact;
 array<bool,15> done=q.live;
 for(;;){
  int remaining=0;
  for(int i=1;i<=n;++i)if(!done[i])++remaining;
  if(!remaining)break;
  int gain=0;const vector<int>* best=nullptr;
  for(auto&c:q.unique){
   int count=0;
   for(int i=1;i<=n;++i)if(!done[i]&&hit(W,q.adj[i],i,c))++count;
   if(count>gain||(count==gain&&best&&c.size()<best->size())){gain=count;best=&c;}
  }
  if(!best||gain<=0)throw runtime_error("couldn't cover witness rows");
  compact.push_back(*best);
  for(int i=1;i<=n;++i)if(!done[i]&&hit(W,q.adj[i],i,*best))done[i]=true;
 }
 assert(compact.size()<=size_t(n));
 numeral(t,1+static_cast<int>(compact.size()));numeral(t,q.label);
 for(auto&u:compact){write_path(t,u);++s.cuts;}
 for(int i=1;i<=n;++i){
  int selected=0;
  for(int j=0;j<(int)compact.size();++j)if(hit(W,q.adj[i],i,compact[j])){selected=j+1;break;}
  assert((!selected)==q.live[i]);
  numeral(t,selected);
  if(!selected){++s.children;build(W,q.adj[i],n+1,todo^(1u<<q.label),t,s,mode,true);}
 }
}
int main(int argc,char**argv){
 if(argc!=4)throw runtime_error("arguments: exact-gates source-output mode");
 ifstream f(argv[1]);ofstream z(argv[2]);if(!f||!z)throw runtime_error("files unavailable");
 int id,ct=0,mode=stoi(argv[3]);S total;
 assert(mode==0||mode==1);
 while(f>>id){
  Matrix W;
  for(auto&r:W)for(int &x:r){f>>x;assert(bool(f)&&0<=x&&x<=500000);}
  S s;string t;build(W,Order{0,7,0,0,0,0,0,0},8,126,t,s,mode);
  assert(!t.empty()&&t.size()<200000);
  z<<id<<' '<<s.tests<<' '<<s.cuts<<' '<<s.children<<' '<<t<<'\n';
  ++ct;total.tests+=s.tests;total.cuts+=s.cuts;total.children+=s.children;total.bytes+=t.size();
 }
 assert(ct==308);
 cout<<"ADAPTIVE "<<mode<<" "<<ct<<" traces "<<total.bytes<<" digits "<<total.tests
     <<" witness checks "<<total.cuts<<" cuts "<<total.children<<" live prefixes\n";
}
'''
p=Q/"adaptive-selected-order-tapes.cpp"
if p.exists():assert p.read_text()==src,p
else:p.write_text(src)
b=(Q/"V848-MATRIX-DOMINANCE-PLAN.json").read_bytes()
assert hashlib.sha256(b).hexdigest()=="112edc9627f01a44f1e16be6c3dfcffff7d79f2448a076e73d349210017aa276"
x=json.loads(b)
s="".join(str(c["id"])+" "+" ".join(map(str,c["matrix"]))+"\n"for c in x["certificates"])
p=Q/"V855-308-GATES.txt"
if p.exists():assert p.read_text()==s,p
else:p.write_text(s)
print("prepared exact 308 common matrices and one-shot adaptive encoder source",hashlib.sha256(p.read_bytes()).hexdigest())

