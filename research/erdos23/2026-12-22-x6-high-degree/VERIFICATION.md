Root strict Lean and all three exact replays (including r=2 and r=3) exited zero. Standard axioms only. Counts: r=2 37 X classes, 64146 structural profiles, 316 degree-matched pairs, zero all-row-degree survivors; r=3 balanced 24 all unsaturated; general r=3 two survivors both unsaturated. Original h=0 and r=0/1 remain open. Worker logs below.

 not Qs:continue
            for (P,pU),(Q,qU) in product(Ps,Qs):
                assert (pu|pU)==(qu|qU)==sideMask
                stat['column_degree_pairs']+=1
                if any(sum(bool(T&U) for U in Q+qt)!=pc(T) for T in P):continue
                if any(sum(bool(T&U) for U in P+pt)!=pc(T) for T in Q):continue
                stat['all_row_degrees']+=1
                result,best=literal(X,pt,qt,P,Q)
                stat[result]+=1
                if best:
                    stat['cut'+str(best[0])]+=1
                    if best[0]>=17:
                        print('BAD',r,edge,pt,qt,P,Q,best,flush=True)
 print('r=',r,stat,round(monotonic()-av,3),flush=True)
for r in map(int,sys.argv[1:]):main(r)
```

### Lean exit 0

```text
'HighX6.outside_degree_cap' depends on axioms: [propext, Quot.sound]
'HighX6.high_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighX6.high_parity' depends on axioms: [propext, Quot.sound]
'HighX6.m_edge_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighX6.mantel_five_contra' depends on axioms: [propext, Quot.sound]
'HighX6.cycle10_edge_bound' depends on axioms: [propext, Quot.sound]
'HighX6.dense_bip_shores' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighX6.split_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighX6.pure_cut_four' depends on axioms: [propext, Quot.sound]
'HighX6.mixed_cut_replace' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighX6.r5_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighX6.r4_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighX6.r4_good_row' depends on axioms: [propext, Quot.sound]
'HighX6.r5_cut' depends on axioms: [propext, Quot.sound]
'HighX6.r4_cut' depends on axioms: [propext, Quot.sound]
'HighX6.h3_pure_46_impossible' depends on axioms: [propext, Quot.sound]
'HighX6.h3_star_55_impossible' depends on axioms: [propext, Quot.sound]
'HighX6.h3_count_mixed_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighX6.r3_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'HighX6.r3_good_row' depends on axioms: [propext, Quot.sound]
'HighX6.r3_special_row' depends on axioms: [propext, Quot.sound]
'HighX6.r3_absent_feature' depends on axioms: [propext, Quot.sound]
'HighX6.r3_cut' depends on axioms: [propext, Quot.sound]
'HighX6.h3_min_loss' depends on axioms: [propext]
'HighX6.h3_min_witness' depends on axioms: [propext]
```

### h3 literal

```text
edge count: 85
unsaturated pairs: [(1, 10), (2, 11), (3, 12), (4, 13), (5, 14), (6, 15), (7, 16)]
largest neighbor-degree sum: 63
exact minimum loss: 14 mask witnesses: [30, 31]
```

### balanced

```text
Counter({'column_degree_pairs': 21558, 'structural_profiles': 6559, 'all_row_degrees': 24, 'unsaturated': 24}) 3.8422923340003763
```

### general r=3

```text
r= 3 Counter({'column_degree_pairs': 3592, 'structural_profiles': 1743, 'graph_classes': 19, 'all_row_degrees': 2, 'unsaturated': 2}) 23.482
```

