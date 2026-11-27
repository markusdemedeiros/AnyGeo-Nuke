module

public import Formalism.LocalRingCardinality.DataDIV
public import Formalism.LocalToGlobal.ProjectiveLattices.CuspidalL2Subspace

@[expose] public section

noncomputable section

namespace GlobalTheory.Mem.Top.Bl

open Formalism.BasicNotions

abbrev GeoP : Type 1 := ∀ D : D7, Formalism.L2.Pj.Core D → DivX D → Prop

def anyGeometry : GeoP := fun _ _ _ => True


end GlobalTheory.Mem.Top.Bl

end
