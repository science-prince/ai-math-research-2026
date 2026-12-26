import WiderH2V38Part08A
import WiderH2V38Part08B

namespace WiderH2V38Part08Split
open WiderH2WindowProd

theorem covered : Claim 22261 22772 :=
  glue WiderH2V38Part08A.covered WiderH2V38Part08B.covered

#print axioms covered
end WiderH2V38Part08Split
