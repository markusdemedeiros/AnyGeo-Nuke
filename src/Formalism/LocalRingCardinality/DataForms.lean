module
public import Formalism.LocalRingCardinality.DataHost
public import Formalism.LocalRingCardinality.DataCoeff
public import Formalism.LocalRingCardinality.DataArith
public import Formalism.LocalRingCardinality.DataKernels
public import Formalism.LocalRingCardinality.DataRows
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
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
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Linter.Style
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
@[expose] public section
noncomputable section
namespace Formalism.BasicNotions
open NumberField
def intW {LL : Type} [Field LL] (Pl : Rows.Places LL) (w : Pl.Pl) : Subring LL where
  carrier := {x | (0 : WithTop ℤ) ≤ Pl.val w x}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg hx hy
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    exact le_trans (le_min hx hy) (AddValuation.map_add _ _ _)
  zero_mem' := by simp
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_neg] at *
    exact hx
namespace ColumnChain
end ColumnChain
theorem Ranks.blk_lt (R : Ranks) {j : ℕ} (hj : j ≤ R.m) (i : Fin (R.N j)) (h : ¬ i.1 < R.k) :
    (i.1 - R.k) / (R.t + 1) < R.m := by
  have hi : i.1 < R.k + j * (R.t + 1) := i.2
  have hlt : i.1 - R.k < R.m * (R.t + 1) :=
    lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ hj)
  exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hlt
structure MemberForms {R : Ranks} (LL : Type) [Field LL] [NumberField LL] [StarRing LL]
    (embLL : LL →+* ℂ) (Pl : Rows.Places LL) (Tau : Type) [Fintype Tau] (hc : Tau → HCParam R)
    (C : ColumnChain R Tau hc) (A : ColumnsAtT R C) (P : PeriodMap R C) where

  lv : ∀ i, A.vT → C.cls i → Type
  [lvAcg : ∀ i v c, AddCommGroup (lv i v c)]
  [lvMod : ∀ i v c, Module (A.Fv v) (lv i v c)]

  lv_rank : ∀ i v c, Module.finrank (A.Fv v) (lv i v c) = R.N i

  fv : ∀ i v c, Module.Dual (A.Fv v) (lv i v c)

  fv_ne : ∀ i v c, fv i v c ≠ 0

  up : ∀ i v c, lv i v c → C.cls i

  upT : ∀ i v c, lv i v c → ((C.Y i → ℂ) ≃ₗ[ℂ] (C.Y i → ℂ))

  lk : ∀ i, A.vT → C.cls i → Type
  [lkAcg : ∀ i v c, AddCommGroup (lk i v c)]
  [lkMod : ∀ i v c, Module (A.Fv v) (lk i v c)]
  lk_rank : ∀ i v c, Module.finrank (A.Fv v) (lk i v c) = R.N i

  te : ∀ i v c, lk i v c

  te_ne : ∀ i v c, te i v c ≠ 0

  dn : ∀ i v c, Module.Dual (A.Fv v) (lk i v c) → C.cls i

  dnT : ∀ i v c, Module.Dual (A.Fv v) (lk i v c) → ((C.Y i → ℂ) ≃ₗ[ℂ] (C.Y i → ℂ))

  dil : ∀ i v, (A.Fv v)ˣ → C.cls i → C.cls i

  dilT : ∀ i v, (A.Fv v)ˣ → C.cls i → ((C.Y i → ℂ) ≃ₗ[ℂ] (C.Y i → ℂ))
  dil_one : ∀ i v c, dil i v 1 c = c
  dil_mul : ∀ i v a b c, dil i v (a * b) c = dil i v a (dil i v b c)

  dil_fv : ∀ i v a c, ∃ e : lv i v (dil i v a c) ≃ₗ[A.Fv v] lv i v c,
    fv i v (dil i v a c) = (a : A.Fv v) • (fv i v c).comp e.toLinearMap

  dil_stab : ∀ i v a c, Nat.card (C.stab i (dil i v a c)) = Nat.card (C.stab i c)

  rhoT_dil : ∀ v a (φ : C.cls 0 → C.Y 0 → ℂ) c, A.rhoT v a φ c = dilT 0 v a c (φ (dil 0 v a c))

  tauOf : Pl.Pl → (A.vT ≃ Tau)

  seenP : Pl.Pl → Bool

  lam : ∀ j, Tau → DomWeight (R.N j)

  lam_eq : ∀ j (hj : j ≤ R.m) τ (i : Fin (R.N j)), ((lam j τ).w i : ℚ) =
    if h : i.1 < R.k then hcToWeightQ (hc τ).u ⟨i.1, h⟩
    else -wG R ((hc τ).e ⟨(i.1 - R.k) / (R.t + 1), R.blk_lt hj i h⟩) ((i.1 - R.k) / (R.t + 1) + 1)

  sg : Tau → DomWeight (R.N R.m - 1)

  Fi : ∀ i, Submodule ℂ (C.cls i → C.Y i → ℂ)

  Fi_zero : Fi 0 = A.Mu0

  ipV : ∀ i, C.cls i → (C.Y i → ℂ) →ₗ⋆[ℂ] (C.Y i → ℂ) →ₗ[ℂ] ℂ

  lat : ℕ → HLat LL
  lat_good : ∀ i, (lat i).Good

  emb : ∀ i, (lat i).V →ₛₗ[embLL] (C.cls i → C.Y i → ℂ)
  emb_basis : ∀ i, LinearIndependent ℂ (fun a => emb i ((lat i).b a)) ∧
    Submodule.span ℂ (Set.range (fun a => emb i ((lat i).b a))) = Fi i

  emb_norm : ∀ i x, (Formalism.HermitianLatticesTheory.majAt (lat i).b (lat i).X (InfinitePlace.mk embLL) x x).re =
    (∑ c, C.wt i c * ipV i c (emb i x c) (emb i x c)).re

  rhoT_lat : ∀ v a x, x ∈ (lat 0).L → ∃ y ∈ (lat 0).L, emb 0 y = A.rhoT v a (emb 0 x)

  Bw : ∀ i (w : Pl.Pl), A.vT → Submodule (intW Pl w) (lat i).V

  Bw_span : ∀ i w v, Submodule.span LL (Bw i w v : Set (lat i).V) = ⊤

  clsP : Type
  [clsPFin : Fintype clsP]

  stabilizer₂ : clsP → Type
  [stabPGrp : ∀ c, Group (stabilizer₂ c)]
  [stabPFin : ∀ c, Finite (stabilizer₂ c)]

  til : clsP → C.cls R.m

  stabMap : ∀ c, stabilizer₂ c →* C.stab R.m (til c)
  stabMap_inj : ∀ c, Function.Injective (stabMap c)

  evz_til : ∀ φ ψ : C.cls R.m → C.Y R.m → ℂ, (∀ c, φ (til c) = ψ (til c)) → P.evz φ = P.evz ψ

  ptC : Submodule ℂ P.Wrow

  ipP : P.Wrow →ₗ⋆[ℂ] P.Wrow →ₗ[ℂ] ℂ

  ptLat : HLat LL
  ptLat_good : ptLat.Good
  ptEmb : ptLat.V →ₛₗ[embLL] P.Wrow
  ptEmb_basis : LinearIndependent ℂ (fun a => ptEmb (ptLat.b a)) ∧
    Submodule.span ℂ (Set.range (fun a => ptEmb (ptLat.b a))) = ptC
  ptEmb_norm : ∀ x, (Formalism.HermitianLatticesTheory.majAt ptLat.b ptLat.X (InfinitePlace.mk embLL) x x).re =
    (ipP (ptEmb x) (ptEmb x)).re

  beOn : Tau → ℝ
  beOn_nonneg : ∀ τ, 0 ≤ beOn τ

  thFree : ∀ i, (LL →+* ℂ) → C.cls i → C.cls (i + 1) → ℝ
  thFree_nonneg : ∀ i s L L', 0 ≤ thFree i s L L'
namespace MemberForms
attribute [instance] MemberForms.lvAcg MemberForms.lvMod MemberForms.lkAcg MemberForms.lkMod
  MemberForms.clsPFin MemberForms.stabPGrp MemberForms.stabPFin
variable {R : Ranks} {LL : Type} [Field LL] [NumberField LL] [StarRing LL] {embLL : LL →+* ℂ}
  {Pl : Rows.Places LL} {Tau : Type} [Fintype Tau] {hc : Tau → HCParam R}
  {C : ColumnChain R Tau hc} {A : ColumnsAtT R C} {P : PeriodMap R C}
  (M : MemberForms LL embLL Pl Tau hc C A P)
def ipC (i : ℕ) (φ ψ : C.cls i → C.Y i → ℂ) : ℂ := ∑ c, C.wt i c * M.ipV i c (φ c) (ψ c)
def ramSub : Submodule LL (M.lat 0).V := Submodule.comap (M.emb 0) A.Mram
end MemberForms
structure GlobalExtra (LL : Type) [Field LL] [NumberField LL] (Tau : Type) where

  Om : Tau → (LL →+* ℂ) → ℝ
  Om_pos : ∀ τ s, 0 < Om τ s

  thOne : (LL →+* ℂ) → ℝ
  thOne_pos : ∀ s, 0 < thOne s
namespace GlobalExtra
end GlobalExtra
end Formalism.BasicNotions
