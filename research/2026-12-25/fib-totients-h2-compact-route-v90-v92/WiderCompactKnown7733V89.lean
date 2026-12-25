import WiderH2AdaptiveDevCore

namespace WiderCompactRouteV89
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def packet (rows : List Row)
    (hb : rows.all staticBounds=true) (hp : rows.all primeLists=true)
    (hc : rows.all (fun r=>decide (smallCoprime r))=true)
    (hw : rows.all wheeled=true) (hg : rows.all (fun r=>decide r.cheapGap)=true) : Packet :=
  ⟨rows.map Row.n,allCertified rows hb hp hc hw hg⟩

private theorem leaf (base width code : Nat) (P : Packet)
    (lo : 4501≤base) (hi : base+width≤31505)
    (verified : WiderH2Route.verifyBlock base width code=true)
    (markers : WiderH2VerifiedChunk.markerOK base width code P.indices=true) :
    Claim base (base+width-1) := by
  intro n hl hh
  have h := WiderH2VerifiedChunk.sound lo hi verified markers P.sound (n-base) (by omega)
  have hn : base+(n-base)=n := by omega
  simpa only [hn] using h

set_option maxRecDepth 60000
set_option maxHeartbeats 8000000

private def p0 : Packet := packet [
  ⟨7748,13585,true,[2, 13, 17, 53, 109, 421, 2213, 2789, 8117],[3, 233, 521]⟩,
  ⟨7844,16325,false,[3, 73, 149, 953, 1483, 2221, 2969, 11987],[2, 5, 61, 3137, 8369]⟩,
  ⟨7909,9609,true,[5, 11, 13, 29, 71, 677, 911, 3391, 6781],[89]⟩,
  ⟨8071,237917,true,[3, 7, 2017, 117043],[13, 6917, 20753]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def p1 : Packet := packet [
  ⟨8095,6921,true,[3, 7, 43, 47, 89, 139, 199, 263, 307, 367, 461, 881, 967, 1409, 2207, 4049, 4969],[5]⟩,
  ⟨8210,26833,true,[2, 13, 137, 421, 829, 1429, 1597, 8693, 18077],[5, 11, 16421]⟩,
  ⟨8225,18237,false,[5, 13, 701, 1973, 3001],[2, 17, 19, 6397]⟩,
  ⟨8227,8513,true,[3, 43, 67, 89, 199, 307, 373, 1597, 1871, 2243, 3571],[37, 113]⟩
] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def P : Packet := (unite p0 p1)
private theorem c7733 : Claim 7733 7764 :=
  leaf 7733 32 1766847065189766746015708542403882442606898500179643718260073004999639047 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c7765 : Claim 7765 7796 :=
  leaf 7765 32 1816318809552141877559621879421188438161870260831215974155697560040956232960 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c7797 : Claim 7797 7828 :=
  leaf 7797 32 75919210226072341470995989052653610658998346461837462756942360673845248 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c7829 : Claim 7829 7860 :=
  leaf 7829 32 1766847488495814116897842377875312196638125132683029473786360494517846017 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c7861 : Claim 7861 7892 :=
  leaf 7861 32 2724478200848223338058401616735299568736330330631803026915672586057771123968 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c7893 : Claim 7893 7924 :=
  leaf 7893 32 34508732145329154810035713409169607598538120450852549722471330251604992 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c7925 : Claim 7925 7956 :=
  leaf 7925 32 1794454052222433558488150185684586232583192574907390374051237966448623630 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c7957 : Claim 7957 7988 :=
  leaf 7957 32 1816319240911280467062823416025747746150690079430430918561059921970637964544 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c7989 : Claim 7989 8020 :=
  leaf 7989 32 34508732151756809098913155695963420427316996095588088078070869286518784 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c8021 : Claim 8021 8052 :=
  leaf 8021 32 1766847067658061244609426503397545742110707234419445436700544340159037441 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c8053 : Claim 8053 8084 :=
  leaf 8053 32 3183858437692251994737673658330702941476978013459020478683061106612532936960 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c8085 : Claim 8085 8116 :=
  leaf 8085 32 6901746758166850812004247862954923132762001022775061562187360113852416 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c8117 : Claim 8117 8148 :=
  leaf 8117 32 1766847910156382039246573198596711754692597684463673094751709062951403521 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c8149 : Claim 8149 8180 :=
  leaf 8149 32 8834370123626864339255500823361760756668877167742522591644081234416503302 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c8181 : Claim 8181 8212 :=
  leaf 8181 32 1760053158629638704898370146256629521270493757861187274698736493171638272 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem c8213 : Claim 8213 8244 :=
  leaf 8213 32 1766847065189791854422650089126937453400496213159603809162190749589438469 P (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem covered : Claim 7733 8244 := (glue (glue (glue (glue c7733 c7765) (glue c7797 c7829)) (glue (glue c7861 c7893) (glue c7925 c7957))) (glue (glue (glue c7989 c8021) (glue c8053 c8085)) (glue (glue c8117 c8149) (glue c8181 c8213))))
#print axioms covered
end WiderCompactRouteV89
