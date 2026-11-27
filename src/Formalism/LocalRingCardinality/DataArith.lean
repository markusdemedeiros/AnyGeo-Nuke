module
public import Formalism.LocalRingCardinality.Params
public import Formalism.HarderNarasimhan.QuotRealize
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
open Module NumberField IsDedekindDomain
noncomputable section
namespace Formalism.BasicNotions
section Val
variable {R : Type} [CommRing R] [IsDedekindDomain R] {L : Type} [Field L] [Algebra R L]
  [IsFractionRing R L]
def vAdd (w : HeightOneSpectrum R) (x : L) : ℤ := - WithZero.log (w.valuation L x)
end Val
section Places
variable (K : Type) [Field K] [NumberField K]
def eWL (w : HeightOneSpectrum (𝓞 K)) : ℕ := w.asIdeal.ramificationIdx ℤ
end Places
structure HLat (K : Type) [Field K] [NumberField K] [StarRing K] where
  V : Type
  [addV : AddCommGroup V]
  [modV : Module K V]
  [modOV : Module (𝓞 K) V]
  [towV : IsScalarTower (𝓞 K) K V]
  ι : Type
  [finι : Fintype ι]
  [decι : DecidableEq ι]
  b : Basis ι K V
  X : InfinitePlace K → Matrix ι ι ℂ
  L : Submodule (𝓞 K) V
attribute [instance] HLat.addV HLat.modV HLat.modOV HLat.towV HLat.finι HLat.decι
namespace HLat
variable {K : Type} [Field K] [NumberField K] [StarRing K] (A : HLat K)
def Good : Prop := (∀ v, IsUnit (A.X v).det) ∧ A.L.FG ∧ Submodule.span K (A.L : Set A.V) = ⊤
def rank : ℕ := Formalism.HN.rkK A.L
def mu : ℝ := Formalism.HN.muDef A.b A.X A.L
def muMax : ℝ := Formalism.HN.muMaxDef A.b A.X A.L
end HLat
section Frame
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Words : Type} [Fintype Words]
def dU (Nu : Words → HLat K) (u : Words) : ℕ := (Nu u).rank
def Rsum (Nu : Words → HLat K) : ℕ := ∑ u, dU Nu u
def sFrame (Nu : Words → HLat K) (h : Words → ℝ) : ℝ :=
  (∑ u, (dU Nu u : ℝ) * ((Nu u).mu - h u)) / (Rsum Nu : ℝ)
end Frame
structure DivData (K : Type) [Field K] [NumberField K] [StarRing K] (Words : Type) [Fintype Words]
    where

  RR : HLat K

  Nu : Words → HLat K

  Bk : ∀ u, (Nu u).V →ₗ[K] Module.Dual K RR.V

  h : Words → ℝ

  HH : ℝ

  HH_ge : sFrame Nu h + RR.muMax ≤ HH

  etaF : ℝ

  Dall : ℕ

  delP : ℝ
  delP_le_one : delP ≤ 1
namespace DivData
end DivData
end Formalism.BasicNotions
