module
public import Formalism.WeaklyAdmissibleFiltrations.StatementPC
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.Perfection
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Frobenius
public import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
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
import Mathlib.Topology.Sheaves.Init
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
@[expose] public section
noncomputable section
namespace Formalism.BasicNotions
open Formalism.WeaklyAdmissibleFiltrations PowerSeries TensorProduct
section Rings
end Rings
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
section Res
end Res
namespace LocWach
end LocWach
section Fam
namespace Loc
variable (l : ℕ) [Fact l.Prime]
abbrev Om : Type := PadicAlgCl l
abbrev GQ : Type := Om l ≃ₐ[ℚ_[l]] Om l
def MaximalUnramifiedExtension : IntermediateField ℚ_[l] (Om l) :=
  IntermediateField.adjoin ℚ_[l] {x | ∃ m : ℕ, 0 < m ∧ ¬ l ∣ m ∧ x ^ m = 1}
abbrev FinExt : Type := {K : IntermediateField ℚ_[l] (Om l) // FiniteDimensional ℚ_[l] K}
variable {l}
def K0 (K : FinExt l) : IntermediateField ℚ_[l] (Om l) := K.1 ⊓ MaximalUnramifiedExtension l
def GK (K : FinExt l) : Subgroup (GQ l) := K.1.fixingSubgroup
def OL (LL : FinExt l) : Subalgebra ℤ_[l] ↥LL.1 := integralClosure ℤ_[l] ↥LL.1
instance maxUnramifiedAlgebra (K : FinExt l) : Algebra ↥(K0 K) ↥K.1 :=
  (IntermediateField.inclusion (inf_le_left : K0 K ≤ K.1)).toAlgebra
instance maxUnramifiedScalarTower (K : FinExt l) : IsScalarTower ℚ_[l] ↥(K0 K) ↥K.1 :=
  IsScalarTower.of_algebraMap_eq fun x => by
    apply Subtype.ext
    rfl
end Loc
open Loc
variable {l : ℕ} [Fact l.Prime]
structure LocRings (l : ℕ) [Fact l.Prime] where
  B : Type
  BdR : Type
  [rB : CommRing B]
  [rdR : CommRing BdR]
  [aQB : Algebra ℚ_[l] B]
  [aUB : Algebra ↥(MaximalUnramifiedExtension l) B]
  [tUB : IsScalarTower ℚ_[l] ↥(MaximalUnramifiedExtension l) B]
  [aOdR : Algebra (Om l) BdR]
  [aQdR : Algebra ℚ_[l] BdR]
  [tQdR : IsScalarTower ℚ_[l] (Om l) BdR]
attribute [instance] LocRings.rB LocRings.rdR LocRings.aQB LocRings.aUB LocRings.tUB LocRings.aOdR
  LocRings.aQdR LocRings.tQdR
instance maxUnramifiedCrisAlgebra (R : LocRings l) (K : FinExt l) : Algebra ↥(K0 K) R.B :=
  ((algebraMap ↥(MaximalUnramifiedExtension l) R.B).comp
    (IntermediateField.inclusion (inf_le_right : K0 K ≤ MaximalUnramifiedExtension l)).toRingHom).toAlgebra
instance maxUnramifiedCrisTower (R : LocRings l) (K : FinExt l) : IsScalarTower ℚ_[l] ↥(K0 K) R.B :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap ℚ_[l] R.B x = algebraMap ↥(MaximalUnramifiedExtension l) R.B (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) x)
    exact IsScalarTower.algebraMap_apply ℚ_[l] ↥(MaximalUnramifiedExtension l) R.B x
instance maxUnramifiedDeRhamTower (R : LocRings l) (K : FinExt l) : IsScalarTower ↥(K0 K) ↥K.1 R.BdR :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
structure LocPrime (l : ℕ) [Fact l.Prime] where
  R : LocRings l
  PD : ∀ K : FinExt l, PeriodData ↥(GK K) ℚ_[l] ↥(K0 K) ↥K.1 R.B R.BdR
  actQ : GQ l →* (R.B ≃ₐ[ℚ_[l]] R.B)
  actQdR : GQ l →* (R.BdR ≃ₐ[ℚ_[l]] R.BdR)
  φB : R.B →ₐ[ℚ_[l]] R.B
  ιB : R.B →ₐ[ℚ_[l]] R.BdR
  tB : R.B
  χQ : GQ l →* ℚ_[l]ˣ
  PD_p : ∀ K : FinExt l, (PD K).p = l
  PD_actB : ∀ (K : FinExt l) (g : ↥(GK K)) b, (PD K).actB g b = actQ (g : GQ l) b
  PD_actdR : ∀ (K : FinExt l) (g : ↥(GK K)) b, (PD K).actdR g b = actQdR (g : GQ l) b
  PD_φ : ∀ (K : FinExt l) b, (PD K).φ b = φB b
  PD_ι : ∀ (K : FinExt l) b, (PD K).ι b = ιB b
  period_datum_t_eq : ∀ K : FinExt l, (PD K).t = tB
  PD_χ : ∀ (K : FinExt l) (g : ↥(GK K)), (((PD K).χ g : ℚ_[l]ˣ) : ℚ_[l]) = χQ (g : GQ l)
  PD_Fil : ∀ (K K' : FinExt l) a, (((PD K).Fil a : Submodule ↥K.1 R.BdR) : Set R.BdR) = ((PD K').Fil a : Set R.BdR)

  actQ_Kur : ∀ (g : GQ l) (c c' : ↥(MaximalUnramifiedExtension l)), g (c : Om l) = (c' : Om l) →
    actQ g (algebraMap ↥(MaximalUnramifiedExtension l) R.B c) = algebraMap ↥(MaximalUnramifiedExtension l) R.B c'
  actQdR_Om : ∀ (g : GQ l) (x : Om l), actQdR g (algebraMap (Om l) R.BdR x) = algebraMap (Om l) R.BdR (g x)

  PD_σ : ∀ (K : FinExt l) (x : ↥(K0 K)), ‖((x : ↥(K0 K)) : Om l)‖ ≤ 1 →
    ‖((((PD K).σ x : ↥(K0 K))) : Om l) - ((x : ↥(K0 K)) : Om l) ^ l‖ < 1

  χQ_cyc : ∀ (g : GQ l) (m : ℕ) (ζ : Om l), ζ ^ (l ^ m) = 1 →
    ∃ a : ℕ, ‖(χQ g : ℚ_[l]) - (a : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(m : ℤ)) ∧ g ζ = ζ ^ a

  ζQ : ℕ → Om l
  ζQ_zero : ζQ 0 = 1
  ζQ_succ : ∀ m, ζQ (m + 1) ^ l = ζQ m
  ζQ_one : ζQ 1 ≠ 1

  v : ∀ LL : FinExt l, AddValuation ↥LL.1 (WithTop ℚ)
  v_l : ∀ LL : FinExt l, v LL (l : ↥LL.1) = 1
  v_O : ∀ (LL : FinExt l) (x : ↥LL.1), 0 ≤ v LL x ↔ x ∈ OL LL
abbrev LocTheory : Type 1 := ∀ (l : ℕ) [Fact l.Prime], LocPrime l
end Fam
section Bridge
open Loc
variable {l : ℕ} [Fact l.Prime]
structure LocBridge (l : ℕ) [Fact l.Prime] (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω]
    (Gw : Subgroup (Ω ≃ₐ[E] Ω)) (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] where
  Kw : FinExt l
  j : Ω →+* Om l
  j_E : ∀ x : E, j (algebraMap E Ω x) ∈ Kw.1
  j_dense : (Kw.1 : Set (Om l)) ⊆ closure (Set.range fun x : E => j (algebraMap E Ω x))
  e : ↥Gw ≃* ↥(GK Kw)
  e_cont : Continuous e
  e_symm_cont : Continuous e.symm
  e_comm : ∀ (g : ↥Gw) (x : Ω), ((e g : ↥(GK Kw)) : GQ l) (j x) = j ((g : Ω ≃ₐ[E] Ω) x)
  LL : FinExt l

  LL_split : ∀ (τ : ↥Kw.1 →ₐ[ℚ_[l]] Om l) (x : ↥Kw.1), τ x ∈ LL.1
  eO : O ≃+* ↥(OL LL)

  eO_alg : ∀ z : ℤ_[l], eO (algebraMap ℤ_[l] O z) = algebraMap ℤ_[l] ↥(OL LL) z
  eO_cont : Continuous eO
  eO_symm_cont : Continuous eO.symm
end Bridge
section PullPD
end PullPD
section PC
open Loc
end PC
section BridgeDefs
open Loc
variable {l : ℕ} [Fact l.Prime]
theorem GK_le {K K' : FinExt l} (h : K.1 ≤ K'.1) : GK K' ≤ GK K := fun _ hg x => hg ⟨x.1, h x.2⟩
namespace LocBridge
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O)
def toLL : O →+* ↥Bw.LL.1 := (algebraMap ↥(OL Bw.LL) ↥Bw.LL.1).comp Bw.eO.toRingHom
def rep {m : ℕ} (r : ↥Gw →* Matrix.GeneralLinearGroup (Fin m) O) :
    Representation ↥Bw.LL.1 ↥(GK Bw.Kw) (Fin m → ↥Bw.LL.1) :=
  ((Matrix.toLinAlgEquiv' : Matrix (Fin m) (Fin m) ↥Bw.LL.1 ≃ₐ[↥Bw.LL.1] _) : _ →* _).comp
    ((Units.coeHom _).comp ((Matrix.GeneralLinearGroup.map Bw.toLL).comp
      (r.comp Bw.e.symm.toMonoidHom)))
def IsCrysW (P : LocPrime l) {m : ℕ} (r : ↥Gw →* Matrix.GeneralLinearGroup (Fin m) O) : Prop :=
  IsCrys (P.PD Bw.Kw) (Bw.rep r)
def IsJumpW (P : LocPrime l) {m : ℕ} (r : ↥Gw →* Matrix.GeneralLinearGroup (Fin m) O)
    (τ : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥Bw.LL.1) (a : ℤ) : Prop :=
  IsJumpV (P.PD Bw.Kw) (Bw.rep r) τ a
def IsdRW (P : LocPrime l) {m : ℕ} (r : ↥Gw →* Matrix.GeneralLinearGroup (Fin m) O) : Prop :=
  let D := DdR (P.PD Bw.Kw) (Bw.rep r)
  @Module.finrank ↥Bw.LL.1 ↥D _ _ (Submodule.module D) = Module.finrank ℚ_[l] ↥Bw.Kw.1 * m
def IsPotCrysW (P : LocPrime l) {m : ℕ} (r : ↥Gw →* Matrix.GeneralLinearGroup (Fin m) O) : Prop :=
  ∃ (K' : FinExt l) (h : Bw.Kw.1 ≤ K'.1),
    IsCrys (P.PD K') ((Bw.rep r).comp (Subgroup.inclusion (GK_le h)))
end LocBridge
end BridgeDefs
end Formalism.BasicNotions
namespace Formalism.BasicNotions
open Loc NNReal
namespace Loc
variable (l : ℕ) [Fact l.Prime]
theorem OC_l_not_unit : ¬ IsUnit ((l : ℕ) : PadicComplexInt l) := by
  intro h
  have h1 := ((PadicComplexInt.integers l).isUnit_iff_valuation_eq_one).mp h
  have h2 : (PadicComplex.valued l).v
      (algebraMap (PadicComplexInt l) (PadicComplex l) ((l : ℕ) : PadicComplexInt l))
      = 1 / (l : ℝ≥0) := by
    rw [map_natCast]
    exact PadicComplex.valuation_p l
  rw [h1] at h2
  have hl : (2 : ℝ≥0) ≤ (l : ℝ≥0) := by exact_mod_cast (Fact.out : l.Prime).two_le
  have : (1 : ℝ≥0) / (l : ℝ≥0) < 1 := by
    rw [div_lt_one (by positivity)]
    exact lt_of_lt_of_le (by norm_num) hl
  exact absurd h2 (ne_of_gt this)
instance factOC : Fact (¬ IsUnit ((l : ℕ) : PadicComplexInt l)) := ⟨OC_l_not_unit l⟩
abbrev OC : Type := ↥(PadicComplexInt l)
abbrev OCb : Type := PreTilt (OC l) l
abbrev Ainf : Type := WittVector l (OCb l)
end Loc
structure LocAinf (l : ℕ) [Fact l.Prime] (P : LocPrime l) where

  actC : GQ l →* (PadicComplex l ≃+* PadicComplex l)
  actC_ext : ∀ (g : GQ l) (x : Om l), actC g (x : PadicComplex l) = ((g x : Om l) : PadicComplex l)
  actC_norm : ∀ (g : GQ l) (y : PadicComplex l), ‖actC g y‖ = ‖y‖

  actT : GQ l →* (OCb l ≃+* OCb l)
  actT_coeff : ∀ (g : GQ l) (x : OCb l) (n : ℕ) (y : OC l),
    PreTilt.coeff n x = Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) y →
      ∃ y' : OC l, (y' : PadicComplex l) = actC g (y : PadicComplex l) ∧
        PreTilt.coeff n (actT g x) = Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) y'

  ζ : ℕ → OC l
  ζ_zero : ζ 0 = 1
  ζ_succ : ∀ n, ζ (n + 1) ^ l = ζ n
  ζ_one : ζ 1 ≠ 1

  ε : OCb l
  ε_coeff : ∀ n, PreTilt.coeff n ε = Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) (ζ n)

  ιA : Ainf l →+* P.R.B
  ιA_inj : Function.Injective ιA
  ιA_act : ∀ (g : GQ l) (a : Ainf l),
    ιA (WittVector.map (actT g : OCb l ≃+* OCb l).toRingHom a) = P.actQ g (ιA a)
  ιA_φ : ∀ a : Ainf l, ιA (WittVector.frobenius a) = P.φB (ιA a)

  ζ_eq : ∀ m, ((ζ m : OC l) : PadicComplex l) = ((P.ζQ m : Om l) : PadicComplex l)

  ainf_image_mem_filtration_zero : ∀ (K : FinExt l) (a : Ainf l), P.ιB (ιA a) ∈ (P.PD K).Fil 0
  ainf_image_mem_filtration_one_iff : ∀ (K : FinExt l) (a : Ainf l), P.ιB (ιA a) ∈ (P.PD K).Fil 1 ↔
    ∃ b : Ainf l, a = (∑ i ∈ Finset.range l,
      (WittVector.teichmuller l ((frobeniusEquiv (OCb l) l).symm ε)) ^ i) * b

  ιA_teich : ∀ (c : ↥(MaximalUnramifiedExtension l)) (m : ℕ), 0 < m → ¬ l ∣ m → (c : Om l) ^ m = 1 → ∀ xb : OCb l,
    (∀ k : ℕ, ∃ y : OC l, (y : PadicComplex l) ^ (l ^ k) = ((c : Om l) : PadicComplex l) ∧ y ^ m = 1 ∧
      PreTilt.coeff k xb = Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) y) →
    ιA (WittVector.teichmuller l xb) = algebraMap ↥(MaximalUnramifiedExtension l) P.R.B c
namespace LocAinf
end LocAinf
end Formalism.BasicNotions
namespace Formalism.BasicNotions
open Loc
namespace Loc
end Loc
namespace LocAinf
end LocAinf
end Formalism.BasicNotions
namespace Formalism.BasicNotions
open Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
section Generic
end Generic
namespace Loc
end Loc
end Formalism.BasicNotions
namespace Formalism.BasicNotions
open Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
section Generic
end Generic
end Formalism.BasicNotions
