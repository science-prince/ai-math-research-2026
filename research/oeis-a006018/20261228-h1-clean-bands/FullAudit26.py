#!/usr/bin/env python3
"""Exact center-two slab replay and post-band renewal. No dependencies."""
import argparse, hashlib, struct, time, json

def boundary(i): return 2 if i==0 else 0 if i==2 else i

def plain(R,N):
    used=[{boundary(i)} for i in range(R)]
    ans=[]
    for j in range(1,N):
        block={boundary(j)}
        col=[boundary(j)]
        for i in range(1,R):
            v=0
            while v in block or v in used[i]:
                v+=1
            used[i].add(v); block.add(v); col.append(v)
        ans.append(col)
    return ans

def bitcolumns(R):
    # Before j, all unused v below max(0,j-R) are excluded by the
    # pigeonhole lemma v+i+1<j for each i<R. Keep exact used bits above.
    used=[1<<boundary(i) for i in range(R)]
    j=1
    while True:
        base=max(0,j-R)
        u=boundary(j)
        col=[u]
        block=1<<(u-base)
        for i in range(1,R):
            u=used[i] | block
            b=(u+1)&~u
            v=base+b.bit_length()-1
            used[i] |= b
            block |= b
            col.append(v)
        width=j-base
        # at j+1, pending endpoints >= j+1 from origins <j+1:
        yield j,col,tuple(u>>(width+1) for u in used)
        j+=1
        if j>R: used=[w>>1 for w in used]


def full_audit():
    payload=json.loads(r'''{"start":{"15":[868704,["882000010378505","77dffffefc87afa","1ffffa9841da9427","2440de7be256bd8","3dbbf77ff5931306","20000a6cecf9","3effd9537146da50","410906ac8eb925af","7ff6ffffffeea025","8000000000115fda","17ffda0000000001","1e80025ff01fffffe","80000000fe0e80ff","37fffffbffff17f00","10ffe40d5f3edf","7ffef405bfbb0c120","fffffbffdb4a87950","2424786af","ffa0065","1ffffffff82005bf9a","2776b08007d0004005","18894f7ff4fffffffa","5c4d0f7bef7fff","7fffa3b2fb84108000","89b00017ab868aaf13"]],"18":[353912,["ec89b00017ab868aaf","137647ffa854797550","13a100800404000011d","c5efffffffbffffea2","3ffffffff83ffb08040","b7e804f7fff","72a53a8d4f57ffffff3","d5ac572008000000dd","1acd66a624a9ff2e","fffe5329959db560000","dc6c9a3fffefffffb13","1ff9b65800010000044c","21c18040000000000b6","306b77ffffffffffffe9","7fb7effffffa1470a958","100805eb8f56a7","7fffffeff7c92abf5516","1820000000036d540aae9","e955e3e0000000010219","14ba3f1ffffffffeffe6","389efdcfffffffb2e2589","760000006a6044d1d876","50cdbffff959fbfdacc6c","6f7360000000000253393","2cb85c2c0000000000102"]],"20":[464861,["1dcb80cae9bef","ffffffec2347f3516410","7c000012000810c4aac1","183fffffffff3ef3b553e","22ee0000000040238765d","1d11fff97affffdc789a2","687269d2e0ccfd","7ffffffffdd963d1f7302","c5d3fdfffffffeeffa59b","ba2c02000000001000260","4bc900000000004dd9da7","33436ffffffffff2207a08","1ffdc80cc6dc2029420054","237f33923dfdfbffeff","5c2d0b2ae2e30000000104","23d2f4c0001c5fbffffffb","111d3dd6b0d66f7fff","ffffeef7df29e569908000","174e85df792110b03000000","8b17a2086deefedcbbffff","31381ecd008000020440041","ec7c0302d2ffffffffffbe","52be7fbf006bfeffffff","7ffaf40ad25fd9401000000","f4280111040020022834ded"]],"23":[892502,["df4909bc490004000000046","20b6f643b6bedbeffffffb9","ac00000000412090affe34b","153fffffffb7dff7f5001cb4","2aaa8000004820006a93d999","15557ffffffecfdc946c2666","a34f0a9881134230188567d","75cb0f5677e5fbffff77a982","c6736a51582a800000019512","398c95aea7de7d7edfbe6aed","6272241a0001028124400026","19d8ddbe5ffffffffdbffffd9","3fffdc721dffeff80a8000000","2000238de2001007f77ffffff","5ffffca040c332cc9fe400000","35fbf3ccd336013c1377","ef041e354000000000083ec8a","10fbe1cabfffffffffffffffd","890000000000022afbb1d0212","24fffffffffffdd5064f3ffef","37e915bbffffffffffdfea4cb8","3d37fa4400000000000004b145","4426e78ba40820000000000065","13d81f775bf7ffffffffffff9a","c85ee8fcffffdffffffffac59d"]]},"bands":[null,[20,28],[126,146],[210,242],[6252,6296],[9598,9654],[7008,7076],[8610,8690],[34795,34887],[580095,580199],[76246,76362],[43900,44028],[196587,196727],[104700,104852],[385036,385200],[868527,868703],null,null,[353699,353911],null,[464624,464860],null,null,[892229,892501],null,null,null,null,null,null,null],"extended":{"15":[[3987949,3988137],97459,["fbf21ebea208000","40de1415df7fff","d7b1ffffa9841da","16c4e00005633a25","188c4c1800048402","233393e7fffffffd","6a5cae743efce5f8","15a3718bc1031a07","c883000000040b27","377cfffffffbf4d8","7d0004bfffff","1fffc001ffb400000","3002382e0000003a0","ffdfffffeffffc5f","28acd50a55040100b","57532af5abfbfeff4","7ffdfffeff9a3b498","800200010065c4b67","65ffffffffff802f","1d9a0000000001fffd","2000158894f7e7fd2","3ffffea776b0a50000","51cb6fbafbebdab9b2","2e349045041400464d","e1a2abc4dd93fffa15"]],"16":[[3988138,3988338],0,["939bbe7ffffffdfa","6c64418000000205","1fffffe0bffed0000","3ffe0012ffff","1ffbc1f5ffffff8b","3e004000008000074","57532af5ab7bfeff4","28acd50a54040100b","100008032e25b3b","ffeffff7fcd1da4c4","680000000001ff400","197fffffffff000177","3ffd4eed6100e00a88","2b1129e6bffffff","49045041409c64da39","36fbafbebff79b25c6","aa1d91360002f570d1"]],"17":[[3988339,3988551],0,["9dfff7fffbfe68ed2","6200080004019712d","65ffffffffff802f","f9a000000000fffd8","1000562253dff07ff7","3fffa9ddacaa000000","36fbafbebf659b25c6","49045041401064da39","af13764fffe8547975"]],"18":[[5926010,5926234],147915,["70d155e26ec9fffd0a","8f2eaa1db1360402f5","8eb17bfdffffaffff","1f714e8401000010000","3fca7dccc8000000000","35823136fffffffff","7affffff7fe6b03bf2e","500000280194fc40d1","30043b4ca8b1a767f7","fcffbc4b3574e589808","19347fffdfffff627239","fff90002000009d8542","4438300000000000886","328a6cfffffffffffffd","7ff9f13d147c41000010","40ec2eb83beffffef","6fbffffffff88d1fcd45","91500000000772e032ba","1e6aaa9f1f00000000081","1845560e0fffbfffff7e","21ab8ac00000040103acb","1e54753fffffeffefc534","4aeabd0a333effffff","7ffb51542f5cdc1000000","124a605777beffffffb"]],"19":[[5926235,5926471],0,["fbfe7fde259aba72c4c","4018021da65458d3b3","1c9b2e00008000027637","300117fff7ffffd8dda","16f6cf9ffffffffffbed","296d70e0000000000000","48ec2eb83beffffef","7ffbf13d147c41000010","82000000003b970195d3","6cffffffffc468fe6a2c","33558383ffffffffdfbc","1ddaa7c7c004000002043","28ea7ffffffbfdf8a690d","1715800000800207596f2","351542f5cd41000000000","4aeabd0a323efffffffff","dacfd4442080000020009"]],"20":[[2275766,2276014],43158,["32ba6fbffffffff88d1","fcd4490000000000772e","1000010040204312ab070","fffffff7fdfbced54f8f","7cf34f497fffffffffba","3830cb0be800800000045","6bd7ffffffff561a8a7bc","14280000000029e575843","ffedb59fa888410000004","124a605777beffffffb","4f66d6d883dbf","1ffffffffb09829277c240","1cea10f3c200f80a000000","2315ef0c3cff17f5ffffff","53328ed5210400000204be","6ccd712adffbfffffdfb61","b7cb7fffffffdeacfc5ccd","83480000000215303a312","1f2e9c39ff1509108200000","d163c600eaf6ed7ddefff","2507b34020000002002503c","5afc4cbfdffffffffffbf43","132243fcf18000800000090","2cd9bc030e7fff7ffffffef","ffdcefa484de24800200000"]],"21":[[4097422,4097682],41382,["77beffffffbffedb59fa8","8841000000400124a6057","16d883dbfffffffffd84c9","927fc2400000000027b36","3fff5cea10f3c200f01400","10002315ef0c3dff0febff","b9feffffffbf6838ce11e","646010000004097c731ee1","865106a2c57b9b7","fffffff79aef95d3a84648","1fffff2e9c39ff150910820","80d567c600eaf6ef7df","2ff77ffbfbffff7f0e507b3","1008000000000080f5ff84c","7fffff7f8291abbc6080100","807d6e54439b2feff","5b7b21db7ffdfffffffdcef"]],"22":[[4097683,4097955],0,["dbfffffffbcd77cae9d423","2400000004328835162bdc","10000003458f1803abdbbdf","ffffbfc9a50e7fc5424420","1a010400202000101e35f09","25feffffffffffefe0820f6","807d6e54439f7feff","7fffff7f8291abbc61c8100","2426f124001000000011882"]],"23":[[5604899,5605183],98238,["d90edbffefffffffee77d24","26b024001000000011880fb","56410000000000815ffc745","1a9ffbfffffffff7ea003a9a","39bfffffffffff32591a964f","6400400000000cda6e569f0","7358fd62a8ee8effdbf7f73e","ca7029d5711710024080881","ffffffe17d934b7ea2244914","1e826cb4815ddbb6eb","1fffffecd4c36342288000008","133b3c9cbdd77fffff7","1007e7effffffffff5aa87e","3feff81800000000000a55785","85ff7d70adb3043ffffffffb","77a00828f524cfbc000000000","c1b4ebfffffffffffff9fa070","3e4b140000000000000605f8f","117ef6a24000000000008abeec","e81095dbff7b22bffff754113","400000000084dd40aca3ba456","3bfffffffffffffffd35c45ba9","7ffd9a037fd714084040000000","265fc8028ebf7b7bfffffff","285d52b2072fffffffffffffff"]],"24":[[5605184,5605480],0,["8a0000000f41365a40aeeddb","75fffffff0bec9a5bf511224","40000004cacf272f75dfffff","1bffffffb2530d8d08a200000","37fdff030100000000014aaf0","80200fcfffffffffffeb550e","77a00828f524cfbc000000001","85ff7d70adb3043fffffffff","f258a0000000000000302fc7e","da75fffffffffffffcfd0381","42576fffffffffffdd5044e2","1fbda890084dd4000022afbb1d","3ffffffff7b22bea6b88b75220","15947748adff","132fe401475fbdfbffffffffdf","6cd01bfeb8a042040000000000","56a6fc6800000000000000142e"]],"25":[[5605481,5605789],0,["3f06d3afffffffffffffe7e81","c0f92c500000000000001817e","117ef6a24000000000008abeec","e81095dbfbd915fffff754113","426ea2b28ee915bb","3ffffffffffffffd4d7116ea04","6cd01bfeb8a042040000000040","132fe401475fbdfbffffffffff","4ac81cbfffffffffffffff5e8a"]]}}''')
    start = payload["start"]
    bands = payload["bands"]
    extended = payload["extended"]
    R=241
    n=892501
    active={}
    for k,interval in enumerate(bands):
        if interval is None: continue
        lo,hi=interval
        assert hi-lo+1 == 12*k-3
        for x in range(lo,hi+1):
            active.setdefault(x,[]).append(k)
    seeds={}
    h=hashlib.sha256()
    fmt=struct.Struct("<"+"H"*R)
    endmap={v[0]-1 : int(k) for k,v in start.items()}
    t0=time.monotonic()
    for j,col,pending in bitcolumns(R):
        h.update(fmt.pack(*(v-j+R for v in col)))
        for k in active.get(j,()):
            assert max(col[:8*k-1]) <= j+4*k-1,(k,j,max(col[:8*k-1]))
        if j in endmap:
            k=endmap[j]; d=8*k-1
            states=list(pending[d:d+25])
            assert [format(w,"x") for w in states]==start[str(k)][1]
            seeds[k]=states
        if j>=n: break
    assert h.hexdigest()=="06080f017fb6a06520c0ea9532321b6c3ec25fb6049e002a234c999d82c7a4e6"
    print("full direct independent",R,n,h.hexdigest(),"seconds",round(time.monotonic()-t0,4),flush=True)
    for a,b in ((15,18),(18,20),(20,23),(23,26)):
        state=seeds[a]
        j0=start[str(a)][0]
        for k in range(a,b):
            pred,bad0,tail=extended[str(k)]
            m=4*k
            r=0
            bad=0
            for j in range(j0,pred[1]+1):
                seen=0
                clean=True
                for i,w in enumerate(state):
                    if not (w&1):
                        v=(w|seen)>>m
                        d=m+(v^(v+1)).bit_length()-1
                        assert d<=8*k-1+i
                        w|=1<<d
                        seen|=1<<d
                        if i<8 and d>m+3:
                            clean=False
                    state[i]=w//2
                if clean: r+=1
                else: r=0;bad+=1
                if r==12*(k+1)-3:
                    assert [j-r+1,j]==pred
                    break
            else: raise AssertionError(k)
            assert bad==bad0 and [format(v,"x") for v in state]==tail
            print("verified",k,pred,bad,"seconds",round(time.monotonic()-t0,4),flush=True)
            j0=pred[1]+1
            state=state[8:]
    print("ALL exact comparison bands, k=1..26",flush=True)

if __name__=="__main__": full_audit()
