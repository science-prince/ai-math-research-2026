import ScopedPack1024
namespace CubicScoped1024
open CubicScopedCosetFinite
set_option maxRecDepth 40000
set_option maxHeartbeats 55000000
#time theorem exactly_21_survivors :
    candidates 896 10 compositeSeeds checkedPeriods=[(8,698),(10,908),(14,698),(16,928),(22,58),(34,1013),(44,698),(52,737),(58,63),(58,431),(64,698),(64,807),(68,698),(74,698),(76,392),(82,63),(88,807),(94,621),(104,698),(106,431),(116,698)] := by decide +kernel
#print axioms exactly_21_survivors
end CubicScoped1024
