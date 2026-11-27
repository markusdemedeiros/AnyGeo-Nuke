module
public import Formalism.LocalRingCardinality.Params
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Bernstein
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
@[expose] public section
namespace Formalism.BasicNotions.Rows
structure OLat (O : Type) [CommRing O] (φ : O →+* ℂ) (V : Type) [AddCommGroup V] [Module ℂ V] where
  gen : Finset V
  span_top : Submodule.span ℂ (gen : Set V) = ⊤
namespace OLat
end OLat
structure Places (LL : Type) [Field LL] where
  Pl : Type
  val : Pl → AddValuation LL (WithTop ℤ)
  conj : Pl → Pl
  conj_conj : ∀ w, conj (conj w) = w
  resChar : Pl → ℕ
  resChar_prime : ∀ w, (resChar w).Prime
  ramIdx : Pl → ℕ
  ramIdx_pos : ∀ w, 0 < ramIdx w

  val_surj : ∀ w (n : ℤ), ∃ x : LL, val w x = ((n : ℤ) : WithTop ℤ)

  val_resChar : ∀ w, val w ((resChar w : ℕ) : LL) = (((ramIdx w : ℕ) : ℤ) : WithTop ℤ)
structure Data (R : Ranks) where

  LL : Type
  [instLL : Field LL]
  embLL : LL →+* ℂ
  places : Places LL

  O : Type
  [instO : CommRing O]
  OtoLL : O →+* LL

  Tau : Type
  [instTau : Fintype Tau]
  card_Tau : Fintype.card Tau = R.f

  Tup : Type
  mu0 : Tup
  muStar : Tup
  muStar' : Tup
  muAt : places.Pl → Tup
  muAt_conj : ∀ w, muAt (places.conj w) = muAt w

  muTw : places.Pl → Tup
  muTw_conj : ∀ w, muTw (places.conj w) = muTw w
  muAt_or : ∀ w, muAt w = mu0 ∨ muAt w = muTw w

  EE : Type
  [instEE : NormedAddCommGroup EE]
  [instEEi : InnerProductSpace ℂ EE]
  [instEEf : FiniteDimensional ℂ EE]
  Drows : ℕ
  onb : OrthonormalBasis (Fin Drows) ℂ EE
  Dall : ℕ
  delp : ℝ
  delp_le_one : delp ≤ 1
  D_eq : (Drows : ℝ) = (1 - delp) * Dall

  EE0 : Type
  [instEE0 : NormedAddCommGroup EE0]
  [instEE0i : InnerProductSpace ℂ EE0]
  [instEE0f : FiniteDimensional ℂ EE0]
  D0 : ℕ
  onb0 : OrthonormalBasis (Fin D0) ℂ EE0

  FT : Type
  [instFT : Fintype FT]
  [instFTd : DecidableEq FT]
  ft : Fin Drows → FT
  ft0 : Fin D0 → FT
  Dstar : ℝ

  Amb : Tup → Type
  [instAmb : ∀ μ, NormedAddCommGroup (Amb μ)]
  [instAmbi : ∀ μ, InnerProductSpace ℂ (Amb μ)]
  [instAmbf : ∀ μ, FiniteDimensional ℂ (Amb μ)]

  Mult : Tup → ℕ → Type
  [instMult : ∀ μ j, NormedAddCommGroup (Mult μ j)]
  [instMulti : ∀ μ j, InnerProductSpace ℂ (Mult μ j)]
  [instMultf : ∀ μ j, FiniteDimensional ℂ (Mult μ j)]
  multZero : ∀ μ, Mult μ 0 ≃ₗᵢ[ℂ] EE
  multTop : ∀ μ, Mult μ R.m ≃ₗᵢ[ℂ] Amb μ

  io : ∀ μ j, Mult μ (j + 1) →ₗ[ℂ] Mult μ j

  Mtilde : ∀ μ, OLat O (embLL.comp OtoLL) (Amb μ)

  eOp : ∀ μ, Amb μ →ₗ[ℂ] Amb μ
  eOp_idem : ∀ μ, eOp μ ∘ₗ eOp μ = eOp μ

  eOp_sa : ∀ μ, (eOp μ).IsSymmetric
  restRowsFiniteGroupCard : ℕ
  restRowsFiniteGroupCard_pos : 0 < restRowsFiniteGroupCard

  Word : Type

  Mu : Word → Type
  [instMu : ∀ u, NormedAddCommGroup (Mu u)]
  [instMui : ∀ u, InnerProductSpace ℂ (Mu u)]
  [instMuf : ∀ u, FiniteDimensional ℂ (Mu u)]
  perCol : ∀ u (μ : Tup), Mu u → Amb μ → ℂ

  Bu : ∀ u, Mu u → EE → ℂ

  ze : Word → Tup → LLˣ
  rowsRest_wordColumnUnit_baseTuple : ∀ u, ze u mu0 = 1

  Mj : ℕ → Type
  [instMj : ∀ j, NormedAddCommGroup (Mj j)]
  [instMji : ∀ j, InnerProductSpace ℂ (Mj j)]
  [instMjf : ∀ j, FiniteDimensional ℂ (Mj j)]

  MjLat : ∀ j, OLat O (embLL.comp OtoLL) (Mj j)

  kaBig : ∀ j, Tau → Fin (R.sigW j).1 → ℤ
  kaSmall : ∀ j, Tau → Fin (R.sigW j).2 → ℤ

  Mt : Tup → ℕ → Type
  [instMt : ∀ μ j, NormedAddCommGroup (Mt μ j)]
  [instMti : ∀ μ j, InnerProductSpace ℂ (Mt μ j)]
  [instMtf : ∀ μ j, FiniteDimensional ℂ (Mt μ j)]
  MtLat : ∀ μ j, OLat O (embLL.comp OtoLL) (Mt μ j)

  MtL : Tup → ℕ → Type
  [instMtL : ∀ μ j, AddCommGroup (MtL μ j)]
  [instMtLm : ∀ μ j, Module LL (MtL μ j)]
  jMt : ∀ μ j, MtL μ j →ₛₗ[embLL] Mt μ j
  jMt_basis : ∀ μ j, ∀ b : Module.Basis (Module.Free.ChooseBasisIndex LL (MtL μ j)) LL (MtL μ j),
    LinearIndependent ℂ (fun i => jMt μ j (b i)) ∧ Submodule.span ℂ (Set.range (fun i => jMt μ j (b i))) = ⊤
  MtLat_sub : ∀ μ j, ∀ x ∈ (MtLat μ j).gen, x ∈ Set.range (jMt μ j)

  eMt : ∀ μ j, Mt μ j →ₗ[ℂ] Mt μ j
  eMt_idem : ∀ μ j, eMt μ j ∘ₗ eMt μ j = eMt μ j
  eMt_sa : ∀ μ j, (eMt μ j).IsSymmetric

  eMt_LL : ∀ μ j (x : MtL μ j), ∃ y : MtL μ j, jMt μ j y = eMt μ j (jMt μ j x)

  thetaP : ∀ μ j, Mt μ j →ₗ[ℂ] Mj j

  isot : ∀ j, FT → Submodule ℂ (Mj j)

  lamP : Tup → ℕ → FT → ℝ

  Ij : Tup → ℕ → places.Pl → ℤ
  jw : Tup → ℕ → places.Pl → ℤ

  etaJ : ℕ → places.Pl → ℚ

  etaJ_nonneg : ∀ j w, 0 ≤ etaJ j w

  shaLen : ℕ → ℕ → ℚ

  shaLen_nonneg : ∀ l e, 0 ≤ shaLen l e
attribute [instance] Data.instLL Data.instO Data.instTau Data.instEE Data.instEEi Data.instEEf
  Data.instAmb Data.instAmbi Data.instAmbf Data.instMult Data.instMulti Data.instMultf
  Data.instMu Data.instMui Data.instMuf Data.instMj Data.instMji Data.instMjf Data.instMt Data.instMti
  Data.instMtf Data.instMtL Data.instMtLm Data.instEE0 Data.instEE0i Data.instEE0f Data.instFT Data.instFTd
namespace Data
end Data
end Formalism.BasicNotions.Rows
