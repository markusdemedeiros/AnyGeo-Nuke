module
public import Formalism.GradedWeylDivisibility.StatementD
public import Formalism.SubspaceCounting.GoodOrbitIntervalTileCondition
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Init
@[expose] public section
open MvPolynomial
noncomputable section
namespace Formalism.MainNotions.G
open Formalism.GradedWeylDivisibility
structure HidaSetting (p n' : ℕ) (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O) : Prop where
  prime : p.Prime
  five_le : 5 ≤ p
  two_le : 2 ≤ n'
  even : Even n'
  frac_alt : IsFractionRing W Qq
  frac_O : IsFractionRing O Kf
  p_unif : Irreducible (p : W)
  res_card : Nat.card (W ⧸ Ideal.span {(p : W)}) = p ^ n'
  eq_sum_herm_smul_frame_of_inW : IsAdicComplete (Ideal.span {(p : W)}) W
  frob : ∀ x : W, ∃ y : W, σ (algebraMap W Qq x) = algebraMap W Qq (x ^ p + (p : W) * y)
  period : σ ^ n' = 1
  ι_comp : ∀ x : W, ι (algebraMap W Qq x) = algebraMap O Kf (j x)
  finite : j.Finite
  complete_O : IsAdicComplete (IsLocalRing.maximalIdeal O) O
  w_sq : w ^ 2 = (p : O)
def colSpan (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K] {k : ℕ}
    (g : Matrix (Fin k) (Fin k) K) : Submodule R (Fin k → K) :=
  Submodule.span R (Set.range fun c : Fin k => fun i => g i c)
def IsLattice (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K] {k : ℕ}
    (L : Submodule R (Fin k → K)) : Prop :=
  ∃ g : Matrix (Fin k) (Fin k) K, IsUnit g.det ∧ L = colSpan R g
def twistVec {Qq Kf : Type*} [Field Qq] [Field Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (s : ℕ) {k : ℕ}
    (v : Fin k → Qq) : Fin k → Kf :=
  fun i => ι ((σ ^ s) (v i))
def extO (O : Type*) {W Qq Kf : Type*} [CommRing W] [Field Qq] [Algebra W Qq] [CommRing O] [Field Kf]
    [Algebra O Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (s : ℕ) {k : ℕ} (L : Submodule W (Fin k → Qq)) :
    Submodule O (Fin k → Kf) :=
  Submodule.span O (twistVec ι σ s '' (L : Set (Fin k → Qq)))
def IsDominant {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) : Prop := ∀ s, Antitone (lam0 s)
def lamAt {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) (s : Fin n') : Fin (m + 1) → ℤ :=
  if Even s.val then lam0 s else fun i => -lam0 s i.rev
def nuOf {m : ℕ} (lam : Fin (m + 1) → ℤ) : Fin (m + 1) → ℕ :=
  fun t => (lam t - lam (Fin.last m)).toNat
end Formalism.MainNotions.G
