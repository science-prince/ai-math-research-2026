import CatalogueFinishV2
import RoomInput1
import RoomInput2
import RoomInput3
import RoomInput4ReboundV2
set_option warningAsError true
set_option maxHeartbeats 0
namespace Wider70CertifiedCatalogue

theorem exact_narrow : OMA.R_oeis_a194697_R1.H1 :=
  Wider70ExactLegacy.original_from_legacy_inputs
    Wider70CachedLeaf1.solution Wider70CachedLeaf2.solution
    Wider70CachedLeaf3.solution Wider70CachedLeaf4.solution

theorem exact_catalogue : type_of% @OMA.S_oeis_a194697.main :=
  Wider70CatalogueFinish.original_full_from_legacy_inputs
    Wider70CachedLeaf1.solution Wider70CachedLeaf2.solution
    Wider70CachedLeaf3.solution Wider70CachedLeaf4.solution

#print axioms exact_narrow
#print axioms exact_catalogue
end Wider70CertifiedCatalogue
