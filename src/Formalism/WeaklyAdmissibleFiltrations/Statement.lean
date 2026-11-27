module
public import Formalism.CoboundaryTransfers.Statement
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Bernstein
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
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Topology.Sheaves.Init
@[expose] public section
noncomputable section
namespace Formalism.WeaklyAdmissibleFiltrations
open Module TensorProduct
namespace FilPhi
end FilPhi
namespace FilPhi
end FilPhi
structure PeriodData (G : Type) [Group G] (Qp K₀ K : Type) [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    (B BdR : Type) [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] where
  p : ℕ
  hp : p.Prime
  finK₀ : FiniteDimensional Qp K₀
  finK : FiniteDimensional Qp K
  σ : K₀ →ₐ[Qp] K₀
  σ_bij : Function.Bijective σ
  actB : G →* (B ≃ₐ[K₀] B)
  invB : ∀ b : B, (∀ g, actB g b = b) → ∃ c : K₀, algebraMap K₀ B c = b
  φ : B →ₐ[Qp] B
  φ_inj : Function.Injective φ
  φ_K₀ : ∀ c : K₀, φ (algebraMap K₀ B c) = algebraMap K₀ B (σ c)
  φ_comm : ∀ g b, φ (actB g b) = actB g (φ b)
  actdR : G →* (BdR ≃ₐ[K] BdR)
  invdR : ∀ b : BdR, (∀ g, actdR g b = b) → ∃ c : K, algebraMap K BdR c = b
  ι : B →ₐ[K₀] BdR
  ι_inj : Function.Injective ι
  ι_comm : ∀ g b, ι (actB g b) = actdR g (ι b)
  Fil : ℤ → Submodule K BdR
  Fil_anti : ∀ a, Fil (a + 1) ≤ Fil a
  one_mem : (1 : BdR) ∈ Fil 0
  Fil_mul : ∀ a b x y, x ∈ Fil a → y ∈ Fil b → x * y ∈ Fil (a + b)
  Fil_exh : ∀ x, ∃ a, x ∈ Fil a
  Fil_sep : ∀ x, (∀ a, x ∈ Fil a) → x = 0
  Fil_G : ∀ g a x, x ∈ Fil a → actdR g x ∈ Fil a
  χ : G →* Qpˣ
  t : B
  t_unit : IsUnit t
  t_act : ∀ g, actB g t = ((χ g : Qpˣ) : Qp) • t
  t_φ : φ t = (p : Qp) • t
  mem_filtration_one : ι t ∈ Fil 1
  not_mem_filtration_two : ι t ∉ Fil 2
  fund : ∀ b : B, φ b = b → ι b ∈ Fil 0 → ∃ c : Qp, algebraMap Qp B c = b
section Galois
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
def actVB (g : G) : V ⊗[Qp] B →ₗ[LL] V ⊗[Qp] B :=
  AlgebraTensorModule.map (ρ g) (((PD.actB g).toAlgHom.toLinearMap).restrictScalars Qp)
def actVdR (g : G) : V ⊗[Qp] BdR →ₗ[LL] V ⊗[Qp] BdR :=
  AlgebraTensorModule.map (ρ g) (((PD.actdR g).toAlgHom.toLinearMap).restrictScalars Qp)
def Dcris : Submodule LL (V ⊗[Qp] B) :=
  ⨅ g : G, LinearMap.ker (actVB PD ρ g - LinearMap.id)
def DdR : Submodule LL (V ⊗[Qp] BdR) :=
  ⨅ g : G, LinearMap.ker (actVdR PD ρ g - LinearMap.id)
def mulVdR (c : K) : V ⊗[Qp] BdR →ₗ[LL] V ⊗[Qp] BdR :=
  AlgebraTensorModule.map LinearMap.id (LinearMap.mulLeft Qp (algebraMap K BdR c))
def DdRE (τ : K →ₐ[Qp] LL) : Submodule LL (V ⊗[Qp] BdR) :=
  DdR PD ρ ⊓ ⨅ c : K, LinearMap.ker (mulVdR (K := K) (BdR := BdR) (V := V) (LL := LL) c - τ c • LinearMap.id)
def FilV (a : ℤ) : Submodule LL (V ⊗[Qp] BdR) :=
  LinearMap.range (AlgebraTensorModule.map (LinearMap.id : V →ₗ[LL] V)
    ((PD.Fil a).restrictScalars Qp).subtype)
def FildR (τ : K →ₐ[Qp] LL) (a : ℤ) : Submodule LL (V ⊗[Qp] BdR) :=
  DdRE PD ρ τ ⊓ FilV PD (LL := LL) (V := V) a
def IsJumpV (τ : K →ₐ[Qp] LL) (a : ℤ) : Prop := FildR PD ρ τ (a + 1) ≠ FildR PD ρ τ a
def IsCrys : Prop := finrank LL ↥(Dcris PD ρ) = finrank Qp K₀ * finrank LL V
end Galois
section Lattice
section Map
end Map
end Lattice
section Rational
end Rational
section AutomorphicFormsHyp
end AutomorphicFormsHyp
section WachLink
end WachLink
section CF
end CF
section Ops
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    [Module O V'] [IsScalarTower O LL V'] {ρ' : Representation LL G V'}
def multV (ρ : Representation LL G V) (τ : K →ₐ[Qp] LL) (a : ℤ) : ℤ :=
  (finrank LL ↥(FildR PD ρ τ a) : ℤ) - finrank LL ↥(FildR PD ρ τ (a + 1))
end Ops
section Published2
end Published2
end Formalism.WeaklyAdmissibleFiltrations
