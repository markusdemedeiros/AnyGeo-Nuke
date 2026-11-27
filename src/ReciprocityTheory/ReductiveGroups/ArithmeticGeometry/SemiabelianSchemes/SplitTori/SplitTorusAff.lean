module
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.Data.Nat.Totient
@[expose] public section
universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace ReciprocityTheory.ChartRestriction.G.Semi
abbrev ZU : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ)
noncomputable abbrev torusRing (R : CommRingCat.{u}) (X : Type u) [AddCommGroup X] : CommRingCat.{u} :=
  CommRingCat.of (AddMonoidAlgebra R X)
noncomputable abbrev splitTorusAff (R : CommRingCat.{u}) (X : Type u) [AddCommGroup X] :
    Over (Spec R) :=
  (Spec (torusRing R X)).asOver (Spec R)
noncomputable def toZ (S : Scheme.{u}) : S ⟶ Spec ZU := specULiftZIsTerminal.from S
noncomputable def splitTorus (S : Scheme.{u}) (X : Type u) [AddCommGroup X] : Over S :=
  (Over.pullback (toZ S)).obj (splitTorusAff ZU X)
noncomputable instance (S : Scheme.{u}) (X : Type u) [AddCommGroup X] :
    GrpObj (splitTorus S X) :=
  Functor.grpObjObj
end ReciprocityTheory.ChartRestriction.G.Semi
