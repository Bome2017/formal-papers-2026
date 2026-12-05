module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Sharma, "Second-Jet Equivariant
   $\eta$ Separations on Lens Spaces", arXiv:2606.06403, https://arxiv.org/abs/2606.06403.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2606_06403.EquivariantSpinLens
public import Papers.arxiv_2606_06403.NormalizedResidualGerm
public import Papers.arxiv_2606_06403.ResidualEtaContinuation

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Residual-Circle Rho Germs, Finite-Cyclic Pairing, and Main Separation (`arXiv:2606.06403`)

This module combines the explicit analytic continuation at `s = 0` of the residual-circle
equivariant `η` series (`ResidualEtaContinuation`) with the normalized trigonometric germ theory
(`NormalizedResidualGerm`) and equivariant spin lens-space bundles (`EquivariantSpinLens`) to
formalize Sections 5.2–5.7 and the Main Theorem (`Theorem 1.1`) of the paper:

* `Papers.arxiv_2606_06403.resEtaAtZero`, `Papers.arxiv_2606_06403.donnellyFactor`,
  `Papers.arxiv_2606_06403.resEtaAtZero_eq_normResEtaGerm`,
  `Papers.arxiv_2606_06403.resEtaAtZero_sub_eq_relResEtaGerm`:
  exact Donnelly-APS normalization factor `κ_P = 1 / (2 P) ≠ 0` linking `resEtaCont P q δ 0`
  to `normResEtaGerm` and `relResEtaGerm` on `{δ : ℝ | |δ| < π / P}` and every pole-free `δ`.
* `Papers.arxiv_2606_06403.ResidualCircleLensSpace`,
  `Papers.arxiv_2606_06403.normResRhoGerm`,
  `Papers.arxiv_2606_06403.normResRhoGerm_eq_relResEtaGerm`,
  `Papers.arxiv_2606_06403.finiteCyclicSubgroup`,
  `Papers.arxiv_2606_06403.finiteCyclicNormRho`:
  the Type-valued residual-circle geometric package `(L(P, q), 𝔰, α_{res}, g_{round})` on
  `LensSpace3 P q` carrying its analytic `3`-manifold structure, unique odd-`P` spin-deck lift
  `spinDeckGen`, residual coordinate-circle action `circleAct`, positive/negative spherical Dirac
  eigenspaces, and `T²`-equivariant `η` series `t2Eta`; normalized relative rho germ `ρ^{norm}`;
  finite cyclic subgroups `G_M = ⟨exp(2πi / M)⟩ ⊂ S¹_{res}`; and pole-free finite-cyclic rho
  class function `ρ^{G_M, norm}`.
* `Papers.arxiv_2606_06403.L25_residual_circle_eta_separation`,
  `Papers.arxiv_2606_06403.L25_finite_order_eta_separation`,
  `Papers.arxiv_2606_06403.residual_circle_rho_jet_separation`,
  `Papers.arxiv_2606_06403.finite_order_residual_circle_rho`:
  the `L(25, 4)` vs `L(25, 9)` equivariant `η` and rho-jet separation (`Φ(0) = 0`, `Φ'(0) = 0`,
  `Φ''(0) = -6080`, `Φ(δ) = -3040 δ² + O(δ⁴)`, and finite-order element separation).
* `Papers.arxiv_2606_06403.square_family_rho_separation_final`,
  `Papers.arxiv_2606_06403.finite_cyclic_secondary_separation`,
  `Papers.arxiv_2606_06403.nonzero_finite_order_trace_pairing`,
  `Papers.arxiv_2606_06403.main_residual_circle_second_jet_separation`:
  full square-family separation for every odd `ℓ ≥ 5` (`P = ℓ²`, `q₁ = ℓ - 1`, `q₂ = 2ℓ - 1`),
  finite-cyclic secondary pairing, and the main second-jet separation theorem.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_06403

open Asymptotics Complex Filter SphereThreeDirac
open scoped Topology

/-! ### 1. Donnelly-APS normalization, residual-circle package, and finite cyclic subgroups -/

/-- Value at `s = 0` of the analytically continued residual-circle equivariant `η` function
`η_{e^{iδ}}(D_{P,q}, 0)` (`resEtaCont P q δ 0`). -/
noncomputable def resEtaAtZero (P : ℕ) (q : (ZMod P)ˣ) (δ : ℝ) : ℂ :=
  resEtaCont P q δ 0

/-- Definitional unfolding of `resEtaAtZero`. -/
theorem resEtaAtZero_def (P : ℕ) (q : (ZMod P)ˣ) (δ : ℝ) :
    resEtaAtZero P q δ = resEtaCont P q δ 0 := (rfl)

/-- Universal `q`-independent Donnelly-APS deck-sum normalization constant `κ_P = 1 / (2 P)`. -/
noncomputable def donnellyFactor (P : ℕ) : ℂ :=
  1 / (2 * (P : ℂ))

/-- Definitional unfolding of `donnellyFactor`. -/
theorem donnellyFactor_def (P : ℕ) :
    donnellyFactor P = 1 / (2 * (P : ℂ)) := (rfl)

/-- Nonvanishing of `donnellyFactor P` whenever `P ≠ 0`. -/
theorem donnellyFactor_ne_zero {P : ℕ} (hP : P ≠ 0) : donnellyFactor P ≠ 0 := by
  rw [donnellyFactor_def, one_div]
  exact inv_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hP))

/-- Agreement of `spinLiftRep P q` (`ResidualEtaContinuation`) with `oddSpinLift P q.val.val`
(`NormalizedResidualGerm`). -/
theorem spinLiftRep_eq_oddSpinLift {P : ℕ} [NeZero P] (q : (ZMod P)ˣ) :
    spinLiftRep P q = oddSpinLift P q.val.val := by
  rw [spinLiftRep_def, oddSpinLift_eq_of_lt (ZMod.val_lt q.val)]
  by_cases hq : Odd q.val.val
  · have hm : q.val.val % 2 = 1 := Nat.odd_iff.mp hq
    simp [hq, hm]
  · have hm : q.val.val % 2 ≠ 1 := fun h ↦ hq (Nat.odd_iff.mpr h)
    simp [hq, hm]

/-- **Lemma (`lem:donnelly-aps-normalization-factor`, single space, pole-free `δ`).** -/
theorem resEtaAtZero_eq_normResEtaGerm_of_sin_ne_zero {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) {δ : ℝ}
    (hsin : ∀ j ∈ Finset.Ico 1 P, Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ) ≠ 0) :
    resEtaAtZero P q δ = donnellyFactor P * (normResEtaGerm P q.val.val δ : ℂ) := by
  have : NeZero P := ⟨by omega⟩
  rw [resEtaAtZero_def, resEtaCont_zero_eq_spinLiftRep_of_sin_ne_zero hP hP3 q hsin,
    donnellyFactor_def, normResEtaGerm_def, spinLiftRep_eq_oddSpinLift q]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_inv]

/-- **Lemma (`lem:donnelly-aps-normalization-factor`, single space).**
For odd `P ≥ 3`, `q ∈ (ℤ/Pℤ)ˣ`, and `|δ| < π / P`,
`η_{e^{iδ}}(D_{P,q}, 0) = κ_P · E^{norm}_{P,q}(δ)`. -/
theorem resEtaAtZero_eq_normResEtaGerm {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q : (ZMod P)ˣ) {δ : ℝ} (hδ : |δ| < Real.pi / (P : ℝ)) :
    resEtaAtZero P q δ = donnellyFactor P * (normResEtaGerm P q.val.val δ : ℂ) :=
  resEtaAtZero_eq_normResEtaGerm_of_sin_ne_zero hP hP3 q fun _ hj ↦
    sin_shift_ne_zero_of_abs_lt_deck (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 hδ

/-- **Lemma (`lem:donnelly-aps-normalization-factor`, relative pair, pole-free `δ`).** -/
theorem resEtaAtZero_sub_eq_relResEtaGerm_of_sin_ne_zero {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q₁ q₂ : (ZMod P)ˣ) {δ : ℝ}
    (hsin : ∀ j ∈ Finset.Ico 1 P, Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ) ≠ 0) :
    resEtaAtZero P q₁ δ - resEtaAtZero P q₂ δ =
      donnellyFactor P * (relResEtaGerm P q₁.val.val q₂.val.val δ : ℂ) := by
  rw [resEtaAtZero_eq_normResEtaGerm_of_sin_ne_zero hP hP3 q₁ hsin,
    resEtaAtZero_eq_normResEtaGerm_of_sin_ne_zero hP hP3 q₂ hsin, relResEtaGerm_def]
  push_cast
  ring

/-- **Lemma (`lem:donnelly-aps-normalization-factor`, relative pair).**
For odd `P ≥ 3`, `q₁, q₂ ∈ (ℤ/Pℤ)ˣ`, and `|δ| < π / P`,
`η_{e^{iδ}}(D_{P,q₁}, 0) - η_{e^{iδ}}(D_{P,q₂}, 0) = κ_P · Φ_{q₁,q₂}(δ)`. -/
theorem resEtaAtZero_sub_eq_relResEtaGerm {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q₁ q₂ : (ZMod P)ˣ) {δ : ℝ} (hδ : |δ| < Real.pi / (P : ℝ)) :
    resEtaAtZero P q₁ δ - resEtaAtZero P q₂ δ =
      donnellyFactor P * (relResEtaGerm P q₁.val.val q₂.val.val δ : ℂ) :=
  resEtaAtZero_sub_eq_relResEtaGerm_of_sin_ne_zero hP hP3 q₁ q₂ fun _ hj ↦
    sin_shift_ne_zero_of_abs_lt_deck (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 hδ

/-- Identity property of the residual coordinate-circle action `coordCircleAct P q`. -/
theorem coordCircleAct_one (P : ℕ) [NeZero P] (q : (ZMod P)ˣ) (y : LensSpace3 P q) :
    coordCircleAct P q 1 y = y := by
  rw [coordCircleAct_def]
  exact t2LensAct_one P q y

/-- Multiplicativity of the residual coordinate-circle action `coordCircleAct P q`. -/
theorem coordCircleAct_mul (P : ℕ) [NeZero P] (q : (ZMod P)ˣ) (u v : Circle)
    (y : LensSpace3 P q) :
    coordCircleAct P q (u * v) y = coordCircleAct P q u (coordCircleAct P q v y) := by
  rw [coordCircleAct_def, coordCircleAct_def, coordCircleAct_def,
    show (u * v, (1 : Circle)) = (u, 1) * (v, 1) by ext <;> simp]
  exact t2LensAct_mul P q (u, 1) (v, 1) y

/-- **Definition (`§5.4`, Residual-circle equivariant spin lens-space package).**
Genuine `Type`-valued geometric package
`𝒴^{res}_{P,q} = (L(P, q), 𝔰, α_{res}, g_{round})` storing the odd lens order `P ≥ 3`,
parameter `q ∈ (ℤ/Pℤ)ˣ`, and unique odd-`P` lifted spin-deck generator `spinDeckGen`
(`ζ_P^P = 1`, `ζ_P^2 = exp(2πi / P)`). -/
structure ResidualCircleLensSpace where
  /-- Order `P` of the cyclic lens quotient `L(P, q) = S³ / ℤ_P`. -/
  P : ℕ
  /-- Positivity of `P`. -/
  neZero : NeZero P
  /-- Oddness of `P`, selecting the unique spin structure `𝔰` on `L(P, q)`. -/
  odd_p : Odd P
  /-- Lower bound `3 ≤ P` ensuring a nontrivial cyclic lens quotient. -/
  three_le : 3 ≤ P
  /-- Quotient rotation parameter `q ∈ (ℤ/Pℤ)ˣ`. -/
  q : (ZMod P)ˣ
  /-- Lifted `ℤ_P`-deck generator `ζ_P ∈ Spin(2)` for the spin structure `𝔰`. -/
  spinDeckGen : Circle
  /-- Order-`P` cocycle condition `ζ_P^P = 1` for the spin lift. -/
  spinDeck_pow : spinDeckGen ^ P = 1
  /-- Double-cover relation `ζ_P^2 = exp(2πi / P)` over `SO(2)`. -/
  spinDeck_sq :
    ((spinDeckGen ^ 2 : Circle) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (P : ℂ))

instance instNeZeroResidualCircleLensSpaceP (Y : ResidualCircleLensSpace) : NeZero Y.P :=
  Y.neZero

namespace ResidualCircleLensSpace

/-- Construct a residual-circle spin lens-space package `𝒴^{res}_{P,q}` from odd `P ≥ 3` and `q`,
using the unique odd-`P` spin-deck lift `oddSpinDeckGen P`. -/
noncomputable def mkCanonical (P : ℕ) [NeZero P] (odd_p : Odd P) (three_le : 3 ≤ P)
    (q : (ZMod P)ˣ) : ResidualCircleLensSpace where
  P := P
  neZero := inferInstance
  odd_p := odd_p
  three_le := three_le
  q := q
  spinDeckGen := oddSpinDeckGen P
  spinDeck_pow := oddSpinDeckGen_pow_p odd_p
  spinDeck_sq := oddSpinDeckGen_sq (NeZero.pos P)

/-- Uniqueness of the spin-deck generator: `Y.spinDeckGen = oddSpinDeckGen Y.P`. -/
theorem spinDeckGen_eq (Y : ResidualCircleLensSpace) :
    Y.spinDeckGen = oddSpinDeckGen Y.P := by
  refine oddSpinDeckGen_unique Y.odd_p Y.spinDeck_pow ?_
  simpa [Circle.coe_pow] using Y.spinDeck_sq

/-- Underlying smooth three-dimensional lens space `L(P, q)` of `Y`. -/
abbrev manifold (Y : ResidualCircleLensSpace) : Type :=
  LensSpace3 Y.P Y.q

open scoped Manifold ContDiff in
/-- Analytic `3`-manifold structure on `Y.manifold`. -/
theorem manifoldStructure (Y : ResidualCircleLensSpace) :
    IsManifold (𝓡 3) ω Y.manifold :=
  lensSpace3_isManifold Y.P Y.q

/-- Coordinate `T²`-action on `Y.manifold`. -/
noncomputable abbrev torusAct (Y : ResidualCircleLensSpace) :
    CoordTorus2 → Y.manifold → Y.manifold :=
  t2LensAct Y.P Y.q

/-- Residual coordinate-circle action `α_{res}` on `Y.manifold`. -/
noncomputable abbrev circleAct (Y : ResidualCircleLensSpace) :
    Circle → Y.manifold → Y.manifold :=
  coordCircleAct Y.P Y.q

/-- Positive spherical Dirac eigenspace `ℰ_k^+(P, q) ⊂ C(S³, ℂ²)` of `Y.manifold`. -/
noncomputable abbrev posEigenspace (Y : ResidualCircleLensSpace) (k : ℕ) :
    Submodule ℂ C(S3Point, ℂ × ℂ) :=
  DiracSphereEigenspacePlus Y.P Y.q k

/-- Negative spherical Dirac eigenspace `ℰ_k^-(P, q) ⊂ C(S³, ℂ²)` of `Y.manifold`. -/
noncomputable abbrev negEigenspace (Y : ResidualCircleLensSpace) (k : ℕ) :
    Submodule ℂ C(S3Point, ℂ × ℂ) :=
  DiracSphereEigenspaceMinus Y.P Y.q k

/-- Positive level-`k` `Spin(2)`-representation on `DiracEigenspacePlus Y.P Y.q k`. -/
noncomputable abbrev posSpin2Rep (Y : ResidualCircleLensSpace) (k : ℕ) :
    Representation ℂ Spin2 (DiracEigenspacePlus Y.P Y.q k) :=
  diracSpin2RepPlus Y.P Y.q k

/-- Negative level-`k` `Spin(2)`-representation on `DiracEigenspaceMinus Y.P Y.q k`. -/
noncomputable abbrev negSpin2Rep (Y : ResidualCircleLensSpace) (k : ℕ) :
    Representation ℂ Spin2 (DiracEigenspaceMinus Y.P Y.q k) :=
  diracSpin2RepMinus Y.P Y.q k

/-- Level-`k` `T²`-equivariant `Spin(2) × Spin(2)` character sum associated with `Y` via
`torusBivarChar`. -/
noncomputable def t2Eta (Y : ResidualCircleLensSpace) (u v : Circle) (s : ℂ) : ℂ :=
  t2EtaFun Y.P Y.q u v s

/-- Holomorphic continuation of `Y.t2Eta (Circle.exp δ) 1 s` to `{s : ℂ | -1 < s.re}`. -/
noncomputable def etaCont (Y : ResidualCircleLensSpace) (δ : ℝ) (s : ℂ) : ℂ :=
  resEtaCont Y.P Y.q δ s

/-- Agreement of `Y.etaCont δ s` with `Y.t2Eta (Circle.exp δ) 1 s` for `6 < s.re` and
analyticity on `{s : ℂ | -1 < s.re}` whenever `|δ| < π / Y.P`. -/
theorem etaCont_matches_t2Eta (Y : ResidualCircleLensSpace) {δ : ℝ}
    (hδ : |δ| < Real.pi / (Y.P : ℝ)) :
    AnalyticOnNhd ℂ (Y.etaCont δ) {s : ℂ | -1 < s.re} ∧
      ∀ s : ℂ, 6 < s.re → Y.etaCont δ s = Y.t2Eta (Circle.exp δ) 1 s :=
  ⟨analyticOnNhd_resEtaCont Y.odd_p Y.three_le Y.q hδ, fun _ hs ↦
    (resEtaCont_hasSum Y.odd_p Y.three_le Y.q hδ hs).2⟩

/-- Residual-circle equivariant `η` value `η_{e^{iδ}}(D_Y, 0)` at `s = 0` for `Y`. -/
noncomputable def etaAtZero (Y : ResidualCircleLensSpace) (δ : ℝ) : ℂ :=
  resEtaAtZero Y.P Y.q δ

/-- Normalized relative residual-circle rho value
`κ_P⁻¹ (η_{e^{iδ}}(D_{Y₁}, 0) - η_{e^{iδ}}(D_{Y₂}, 0))` attached to two packages `Y₁, Y₂`. -/
noncomputable def normRho (Y₁ Y₂ : ResidualCircleLensSpace) (δ : ℝ) : ℂ :=
  (donnellyFactor Y₁.P)⁻¹ * (Y₁.etaAtZero δ - Y₂.etaAtZero δ)

end ResidualCircleLensSpace

/-- Normalized relative residual-circle rho germ `ρ^{norm}_δ(P; q₁, q₂) =
κ_P⁻¹ (η_{e^{iδ}}(D_{P,q₁}, 0) - η_{e^{iδ}}(D_{P,q₂}, 0))` (`§5.4`). -/
noncomputable def normResRhoGerm (P : ℕ) (q₁ q₂ : (ZMod P)ˣ) (δ : ℝ) : ℂ :=
  (donnellyFactor P)⁻¹ * (resEtaAtZero P q₁ δ - resEtaAtZero P q₂ δ)

/-- Definitional unfolding of `normResRhoGerm`. -/
theorem normResRhoGerm_def (P : ℕ) (q₁ q₂ : (ZMod P)ˣ) (δ : ℝ) :
    normResRhoGerm P q₁ q₂ δ =
      (donnellyFactor P)⁻¹ * (resEtaAtZero P q₁ δ - resEtaAtZero P q₂ δ) := (rfl)

/-- Whenever `Y₁.P = Y₂.P`, `Y₁.normRho Y₂` reduces identically to `normResRhoGerm`. -/
theorem ResidualCircleLensSpace.normRho_eq_normResRhoGerm {Y₁ Y₂ : ResidualCircleLensSpace}
    (hP : Y₁.P = Y₂.P) (δ : ℝ) :
    Y₁.normRho Y₂ δ =
      normResRhoGerm Y₁.P Y₁.q (cast (congrArg (fun n : ℕ ↦ (ZMod n)ˣ) hP.symm) Y₂.q) δ := by
  cases Y₁ with | mk P₁ nz₁ o₁ t₁ q₁ g₁ p₁ s₁ =>
  cases Y₂ with | mk P₂ nz₂ o₂ t₂ q₂ g₂ p₂ s₂ =>
  dsimp only at hP
  subst hP
  rfl

/-- Pole-free reduction of `normResRhoGerm P q₁ q₂ δ` to
`(relResEtaGerm P q₁.val.val q₂.val.val δ : ℂ)`. -/
theorem normResRhoGerm_eq_relResEtaGerm_of_sin_ne_zero {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q₁ q₂ : (ZMod P)ˣ) {δ : ℝ}
    (hsin : ∀ j ∈ Finset.Ico 1 P, Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + δ) ≠ 0) :
    normResRhoGerm P q₁ q₂ δ = (relResEtaGerm P q₁.val.val q₂.val.val δ : ℂ) := by
  have hne : donnellyFactor P ≠ 0 := donnellyFactor_ne_zero (by omega)
  rw [normResRhoGerm_def, resEtaAtZero_sub_eq_relResEtaGerm_of_sin_ne_zero hP hP3 q₁ q₂ hsin,
    inv_mul_cancel_left₀ hne]

/-- On `{δ : ℝ | |δ| < π / P}` for odd `P ≥ 3`, `normResRhoGerm P q₁ q₂ δ` equals the
normalized relative germ `(relResEtaGerm P q₁.val.val q₂.val.val δ : ℂ)`. -/
theorem normResRhoGerm_eq_relResEtaGerm {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q₁ q₂ : (ZMod P)ˣ) {δ : ℝ} (hδ : |δ| < Real.pi / (P : ℝ)) :
    normResRhoGerm P q₁ q₂ δ = (relResEtaGerm P q₁.val.val q₂.val.val δ : ℂ) :=
  normResRhoGerm_eq_relResEtaGerm_of_sin_ne_zero hP hP3 q₁ q₂ fun _ hj ↦
    sin_shift_ne_zero_of_abs_lt_deck (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 hδ

/-- Package-level reduction of `Y₁.normRho Y₂ δ` to `relResEtaGerm` on `|δ| < π / Y₁.P` when
`Y₁ = mkCanonical P o₁ t₁ q₁` and `Y₂ = mkCanonical P o₂ t₂ q₂`. -/
theorem ResidualCircleLensSpace.normRho_canonical_eq_relResEtaGerm {P : ℕ} [NeZero P]
    (o₁ o₂ : Odd P) (t₁ t₂ : 3 ≤ P) (q₁ q₂ : (ZMod P)ˣ) {δ : ℝ}
    (hδ : |δ| < Real.pi / (P : ℝ)) :
    (ResidualCircleLensSpace.mkCanonical P o₁ t₁ q₁).normRho
        (ResidualCircleLensSpace.mkCanonical P o₂ t₂ q₂) δ =
      (relResEtaGerm P q₁.val.val q₂.val.val δ : ℂ) :=
  normResRhoGerm_eq_relResEtaGerm o₁ t₁ q₁ q₂ hδ

/-- Real-valued part of `normResRhoGerm`. -/
noncomputable def normResRhoGermReal (P : ℕ) (q₁ q₂ : (ZMod P)ˣ) (δ : ℝ) : ℝ :=
  (normResRhoGerm P q₁ q₂ δ).re

/-- Definitional unfolding of `normResRhoGermReal`. -/
theorem normResRhoGermReal_def (P : ℕ) (q₁ q₂ : (ZMod P)ˣ) (δ : ℝ) :
    normResRhoGermReal P q₁ q₂ δ = (normResRhoGerm P q₁ q₂ δ).re := (rfl)

/-- On `{δ : ℝ | |δ| < π / P}`, `normResRhoGermReal` agrees identically with `relResEtaGerm`. -/
theorem normResRhoGermReal_eq_relResEtaGerm {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q₁ q₂ : (ZMod P)ˣ) {δ : ℝ} (hδ : |δ| < Real.pi / (P : ℝ)) :
    normResRhoGermReal P q₁ q₂ δ = relResEtaGerm P q₁.val.val q₂.val.val δ := by
  rw [normResRhoGermReal_def, normResRhoGerm_eq_relResEtaGerm hP hP3 q₁ q₂ hδ, Complex.ofReal_re]

private lemma normResRhoGerm_eventuallyEq {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q₁ q₂ : (ZMod P)ˣ) :
    normResRhoGerm P q₁ q₂ =ᶠ[nhds (0 : ℝ)]
      fun δ ↦ (relResEtaGerm P q₁.val.val q₂.val.val δ : ℂ) := by
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : 0 < Real.pi / (P : ℝ) := div_pos Real.pi_pos hP0
  refine Filter.Eventually.mono (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr) fun δ hδ ↦ ?_
  exact normResRhoGerm_eq_relResEtaGerm hP hP3 q₁ q₂ (abs_lt.mpr hδ)

private lemma deriv_normResRhoGerm_zero {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q₁ q₂ : (ZMod P)ˣ) :
    deriv (normResRhoGerm P q₁ q₂) 0 =
      ((deriv (relResEtaGerm P q₁.val.val q₂.val.val) 0 : ℝ) : ℂ) := by
  have hev := normResRhoGerm_eventuallyEq hP hP3 q₁ q₂
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : 0 < Real.pi / (P : ℝ) := div_pos Real.pi_pos hP0
  have hd : DifferentiableAt ℝ (relResEtaGerm P q₁.val.val q₂.val.val) 0 :=
    (analyticOnNhd_relResEtaGerm (by omega : 1 < P) q₁.val.val q₂.val.val 0
      (by simpa [abs_zero] using hr)).differentiableAt
  rw [hev.deriv_eq, hd.hasDerivAt.ofReal_comp.deriv]

private lemma iteratedDeriv_two_normResRhoGerm_zero {P : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (q₁ q₂ : (ZMod P)ˣ) :
    iteratedDeriv 2 (normResRhoGerm P q₁ q₂) 0 =
      ((iteratedDeriv 2 (relResEtaGerm P q₁.val.val q₂.val.val) 0 : ℝ) : ℂ) := by
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : 0 < Real.pi / (P : ℝ) := div_pos Real.pi_pos hP0
  have han := analyticOnNhd_relResEtaGerm (by omega : 1 < P) q₁.val.val q₂.val.val
  have hev_deriv : deriv (normResRhoGerm P q₁ q₂) =ᶠ[nhds (0 : ℝ)]
      fun δ ↦ ((deriv (relResEtaGerm P q₁.val.val q₂.val.val) δ : ℝ) : ℂ) := by
    have hev1 : deriv (normResRhoGerm P q₁ q₂) =ᶠ[nhds (0 : ℝ)]
        deriv (fun δ ↦ (relResEtaGerm P q₁.val.val q₂.val.val δ : ℂ)) :=
      (normResRhoGerm_eventuallyEq hP hP3 q₁ q₂).deriv
    have hev2 : deriv (fun δ ↦ (relResEtaGerm P q₁.val.val q₂.val.val δ : ℂ)) =ᶠ[nhds (0 : ℝ)]
        fun δ ↦ ((deriv (relResEtaGerm P q₁.val.val q₂.val.val) δ : ℝ) : ℂ) := by
      refine Filter.Eventually.mono (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr) fun δ hδ ↦ ?_
      have hd : DifferentiableAt ℝ (relResEtaGerm P q₁.val.val q₂.val.val) δ :=
        (han δ (abs_lt.mpr hδ)).differentiableAt
      exact hd.hasDerivAt.ofReal_comp.deriv
    exact hev1.trans hev2
  have hd2 : DifferentiableAt ℝ (deriv (relResEtaGerm P q₁.val.val q₂.val.val)) 0 :=
    (han 0 (by simpa [abs_zero] using hr)).deriv.differentiableAt
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one, hev_deriv.deriv_eq,
    hd2.hasDerivAt.ofReal_comp.deriv]

/-- Finite cyclic subgroup `G_M = ⟨exp(2πi / M)⟩ ⊂ S¹_{res}` of the residual circle (`§5.7`).
Here `δ = π / M` is the `Spin(2)` half-angle, so `g_δ = exp(2 i δ) = exp(2πi / M)` has order
dividing `M` in `S¹_{res}`. -/
noncomputable def finiteCyclicSubgroup (M : ℕ) : Subgroup Circle :=
  Subgroup.zpowers (Circle.exp (2 * Real.pi / (M : ℝ)))

/-- Definitional unfolding of `finiteCyclicSubgroup`. -/
theorem finiteCyclicSubgroup_def (M : ℕ) :
    finiteCyclicSubgroup M = Subgroup.zpowers (Circle.exp (2 * Real.pi / (M : ℝ))) := (rfl)

/-- Distinguished residual-circle generator `g_M = exp(2πi / M)` inside `finiteCyclicSubgroup M`. -/
noncomputable def finiteCyclicGen (M : ℕ) : finiteCyclicSubgroup M :=
  ⟨Circle.exp (2 * Real.pi / (M : ℝ)), Subgroup.mem_zpowers _⟩

/-- Every generator `exp(2πi / M)` for `0 < M` has finite order dividing `M` in `S¹_{res}`,
and equals `(Circle.exp (π / M)) ^ 2`. -/
theorem isOfFinOrder_circleExp_two_pi_div {M : ℕ} (hM : 0 < M) :
    IsOfFinOrder (Circle.exp (2 * Real.pi / (M : ℝ))) := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨M, hM, ?_⟩
  apply Subtype.ext
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Circle.coe_pow, Circle.coe_exp, ← Complex.exp_nat_mul, Circle.coe_one]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  field_simp [hM0]

/-- Double-cover relation `finiteCyclicGen M = (Circle.exp (π / M)) ^ 2`. -/
theorem finiteCyclicGen_eq_sq_spinLift (M : ℕ) :
    (finiteCyclicGen M : Circle) = Circle.exp (Real.pi / (M : ℝ)) ^ 2 := by
  apply Subtype.ext
  change (Circle.exp (2 * Real.pi / (M : ℝ)) : ℂ) =
    ((Circle.exp (Real.pi / (M : ℝ)) ^ 2 : Circle) : ℂ)
  rw [Circle.coe_pow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- For `0 < M`, `finiteCyclicSubgroup M` is a finite cyclic subgroup of `S¹_{res}`. -/
theorem finite_finiteCyclicSubgroup {M : ℕ} (hM : 0 < M) :
    Finite (finiteCyclicSubgroup M) := by
  rw [finiteCyclicSubgroup_def]
  exact (isOfFinOrder_circleExp_two_pi_div hM).finite_zpowers

/-- Normalized finite-cyclic equivariant rho class function `ρ^{G_M, norm}_{q₁, q₂}` on
`G_M = ⟨exp(2πi / M)⟩ ⊂ S¹_{res}` (`§5.7`), evaluated at the half-angle `Complex.arg h / 2`. -/
noncomputable def finiteCyclicNormRho (P : ℕ) (q₁ q₂ : (ZMod P)ˣ) (M : ℕ)
    (h : finiteCyclicSubgroup M) : ℂ :=
  normResRhoGerm P q₁ q₂ (Complex.arg ((h : Circle) : ℂ) / 2)

/-- Definitional unfolding of `finiteCyclicNormRho`. -/
theorem finiteCyclicNormRho_def (P : ℕ) (q₁ q₂ : (ZMod P)ˣ) (M : ℕ)
    (h : finiteCyclicSubgroup M) :
    finiteCyclicNormRho P q₁ q₂ M h =
      normResRhoGerm P q₁ q₂ (Complex.arg ((h : Circle) : ℂ) / 2) := (rfl)

/-- Conjugation invariance showing `finiteCyclicNormRho` is a class function on `G_M`. -/
theorem finiteCyclicNormRho_conj (P : ℕ) (q₁ q₂ : (ZMod P)ˣ) (M : ℕ)
    (a h : finiteCyclicSubgroup M) :
    finiteCyclicNormRho P q₁ q₂ M (a * h * a⁻¹) = finiteCyclicNormRho P q₁ q₂ M h := by
  have hcomm : a * h * a⁻¹ = h := by
    apply Subtype.ext
    change (a : Circle) * (h : Circle) * (a : Circle)⁻¹ = (h : Circle)
    rw [mul_comm (a : Circle) (h : Circle), mul_inv_cancel_right]
  rw [hcomm]

/-- Whenever `Nat.Coprime M P` and `3 ≤ M`, every group element `h ∈ G_M = finiteCyclicSubgroup M`
has half-angle `δ = Complex.arg h / 2` completely free of deck poles `sin(π j / P + δ) ≠ 0`
(`1 ≤ j < P`), so `finiteCyclicNormRho P q₁ q₂ M h` matches `relResEtaGerm` without fallback. -/
theorem finiteCyclicSubgroup_pole_free {P M : ℕ} (hM : 3 ≤ M) (hcop : Nat.Coprime M P)
    (h : finiteCyclicSubgroup M) :
    ∀ j ∈ Finset.Ico 1 P,
      Real.sin (Real.pi * (j : ℝ) / (P : ℝ) + Complex.arg ((h : Circle) : ℂ) / 2) ≠ 0 := by
  have hM_pos : 0 < M := by omega
  have hpow : (h : Circle) ^ M = 1 := by
    rcases Subgroup.mem_zpowers_iff.mp h.2 with ⟨k, hk⟩
    rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm k (M : ℤ), zpow_mul, zpow_natCast]
    have hgM : Circle.exp (2 * Real.pi / (M : ℝ)) ^ M = 1 := by
      apply Subtype.ext
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      rw [Circle.coe_pow, Circle.coe_exp, ← Complex.exp_nat_mul, Circle.coe_one]
      convert Complex.exp_two_pi_mul_I using 2
      push_cast; field_simp [hM0]
    rw [hgM, one_zpow]
  have hexp_eq : Complex.exp (Complex.arg ((h : Circle) : ℂ) * Complex.I) = ((h : Circle) : ℂ) := by
    simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I ((h : Circle) : ℂ)
  have hpowC : Complex.exp ((M : ℂ) * (Complex.arg ((h : Circle) : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, hexp_eq, ← Circle.coe_pow, hpow, Circle.coe_one]
  obtain ⟨t, ht⟩ := Complex.exp_eq_one_iff.mp hpowC
  have harg : Complex.arg ((h : Circle) : ℂ) = 2 * Real.pi * (t : ℝ) / (M : ℝ) := by
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hC : (Complex.arg ((h : Circle) : ℂ) : ℂ) =
        2 * (Real.pi : ℂ) * (t : ℂ) / (M : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      apply mul_right_cancel₀ hM0
      calc (Complex.arg ((h : Circle) : ℂ) : ℂ) * Complex.I * (M : ℂ)
          = (M : ℂ) * (Complex.arg ((h : Circle) : ℂ) * Complex.I) := by ring
        _ = (t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := ht
        _ = (2 * (Real.pi : ℂ) * (t : ℂ) / (M : ℂ)) * Complex.I * (M : ℂ) := by
            field_simp [hM0]
    exact_mod_cast hC
  intro j hj hsin0
  rcases Finset.mem_Ico.mp hj with ⟨hj1, hjP⟩
  rw [harg, Real.sin_eq_zero_iff] at hsin0
  obtain ⟨k, hk⟩ := hsin0
  have hP_pos : 0 < P := by omega
  have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hR : (j : ℝ) * (M : ℝ) + (P : ℝ) * (t : ℝ) = (k : ℝ) * (P : ℝ) * (M : ℝ) := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    have h1 := congrArg (· * ((P : ℝ) * (M : ℝ))) hk
    have h2 : (k : ℝ) * Real.pi * ((P : ℝ) * (M : ℝ)) =
        ((k : ℝ) * (P : ℝ) * (M : ℝ)) * Real.pi := by ring
    have h3 : (Real.pi * (j : ℝ) / (P : ℝ) + 2 * Real.pi * (t : ℝ) / (M : ℝ) / 2) *
        ((P : ℝ) * (M : ℝ)) = ((j : ℝ) * (M : ℝ) + (P : ℝ) * (t : ℝ)) * Real.pi := by
      field_simp [hP0, hM0]
    linarith
  have hint : (j : ℤ) * (M : ℤ) + (P : ℤ) * t = k * (P : ℤ) * (M : ℤ) := by exact_mod_cast hR
  have hdvd : (P : ℤ) ∣ (j : ℤ) * (M : ℤ) := ⟨k * (M : ℤ) - t, by linarith⟩
  have hj_dvd : P ∣ j * M := Int.ofNat_dvd.mp hdvd
  have hle : P ≤ j := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_right hj_dvd)
  omega

/-- For `Nat.Coprime M P`, `3 ≤ M`, odd `P ≥ 3`, every `h ∈ G_M` evaluates `finiteCyclicNormRho`
to `relResEtaGerm` without any pole-hitting fallback. -/
theorem finiteCyclicNormRho_eq_relResEtaGerm {P M : ℕ} (hP : Odd P) (hP3 : 3 ≤ P)
    (hM : 3 ≤ M) (hcop : Nat.Coprime M P) (q₁ q₂ : (ZMod P)ˣ) (h : finiteCyclicSubgroup M) :
    finiteCyclicNormRho P q₁ q₂ M h =
      (relResEtaGerm P q₁.val.val q₂.val.val (Complex.arg ((h : Circle) : ℂ) / 2) : ℂ) :=
  normResRhoGerm_eq_relResEtaGerm_of_sin_ne_zero hP hP3 q₁ q₂
    (finiteCyclicSubgroup_pole_free hM hcop h)

/-- Evaluating `finiteCyclicNormRho` at the distinguished generator `g_M = exp(2πi / M)` (`3 ≤ M`)
recovers `normResRhoGerm P q₁ q₂ (π / M)`. -/
theorem finiteCyclicNormRho_gen_eq {P M : ℕ} (hM : 3 ≤ M) (q₁ q₂ : (ZMod P)ˣ) :
    finiteCyclicNormRho P q₁ q₂ M (finiteCyclicGen M) =
      normResRhoGerm P q₁ q₂ (Real.pi / (M : ℝ)) := by
  have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2 : (2 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 2 < M)
  have h1 : -Real.pi < 2 * Real.pi / (M : ℝ) :=
    lt_trans (neg_lt_zero.mpr Real.pi_pos) (div_pos (mul_pos two_pos Real.pi_pos) hM0)
  have h2 : 2 * Real.pi / (M : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hM0]
    nlinarith [Real.pi_pos]
  rw [finiteCyclicNormRho_def]
  change normResRhoGerm P q₁ q₂
      (Complex.arg ((Circle.exp (2 * Real.pi / (M : ℝ)) : Circle) : ℂ) / 2) =
    normResRhoGerm P q₁ q₂ (Real.pi / (M : ℝ))
  rw [Circle.arg_exp h1 h2]
  congr 1
  field_simp

/-- Evaluation pairing `ev_g(F) = F(g)` on complex-valued functions on `G`. -/
def evalPairing {G : Type*} (g : G) (F : G → ℂ) : ℂ := F g

/-- Simplification lemma for `evalPairing`. -/
theorem evalPairing_apply {G : Type*} (g : G) (F : G → ℂ) :
    evalPairing g F = F g := (rfl)

/-! ### 2. `L(25, 4)` vs `L(25, 9)` equivariant `η` and rho-jet separation (`§5.3–5.4`) -/

/-- Canonical unit in `(ℤ/Pℤ)ˣ` attached to a natural number `a` with `Nat.Coprime a P`. -/
def unitZMod (P a : ℕ) (h : Nat.Coprime a P) : (ZMod P)ˣ :=
  ZMod.unitOfCoprime a h

/-- Definitional unfolding of `unitZMod`. -/
theorem unitZMod_def (P a : ℕ) (h : Nat.Coprime a P) :
    unitZMod P a h = ZMod.unitOfCoprime a h := (rfl)

/-- For `a < P`, `(unitZMod P a h).val.val = a`. -/
theorem unitZMod_val_val {P a : ℕ} (h : Nat.Coprime a P) (ha : a < P) :
    (unitZMod P a h).val.val = a := by
  rw [unitZMod_def, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt ha]

private lemma relResEtaGerm_25_O_delta_pow4 :
    (fun δ : ℝ ↦ relResEtaGerm 25 4 9 δ - (-3040) * δ ^ 2) =O[nhds (0 : ℝ)]
      (fun δ : ℝ ↦ δ ^ 4) := by
  let f : ℝ → ℝ := relResEtaGerm 25 4 9
  let r : ℝ := Real.pi / 50
  have hr : 0 < r := div_pos Real.pi_pos (by norm_num)
  have han : AnalyticOnNhd ℝ f {δ : ℝ | |δ| < Real.pi / 25} := by
    simpa [f] using analyticOnNhd_relResEtaGerm (by decide : 1 < 25) 4 9
  have hmem : ∀ y ∈ Set.Icc (0 : ℝ) r, |y| < Real.pi / 25 := fun y hy ↦ by
    rw [abs_of_nonneg hy.1]
    exact hy.2.trans_lt (by dsimp [r]; linarith [Real.pi_pos])
  have hcd : ContDiffOn ℝ ((3 : ℕ) + 1) f (Set.Icc 0 r) := fun y hy ↦
    ((han y (hmem y hy)).contDiffAt.of_le le_top).contDiffWithinAt
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound hcd
  have hf0 : f 0 = 0 := L25_ordinary_eta_cancellation
  have hf1 : deriv f 0 = 0 := L25_first_order_blindness
  have hf2 : iteratedDeriv 2 f 0 = -6080 := L25_exact_second_derivative
  have hf3 : iteratedDeriv 3 f 0 = 0 := by
    have heven : (fun x : ℝ ↦ f (-x)) = f := funext L25_pairing_symmetry.2.2
    have hd := congrArg (fun g : ℝ → ℝ ↦ iteratedDeriv 3 g 0) heven
    rw [iteratedDeriv_comp_neg, neg_zero, show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_smul] at hd
    linarith
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) r) := uniqueDiffOn_Icc hr
  have htay : ∀ x : ℝ, taylorWithinEval f 3 (Set.Icc 0 r) 0 x = (-3040) * x ^ 2 := by
    intro x
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hk (k : ℕ) : iteratedDerivWithin k f (Set.Icc 0 r) 0 = iteratedDeriv k f 0 :=
      iteratedDerivWithin_eq_iteratedDeriv hu
        ((han 0 (by simpa [abs_zero, r] using hr)).contDiffAt.of_le le_top)
        (Set.left_mem_Icc.mpr hr.le)
    rw [hk 0, hk 1, hk 2, hk 3, iteratedDeriv_zero, iteratedDeriv_one, hf0, hf1, hf2, hf3]
    norm_num [Nat.factorial]
    ring
  refine isBigO_iff.mpr ⟨C, ?_⟩
  refine Filter.Eventually.mono (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr) fun δ hδ ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ δ ^ 4 by positivity)]
  by_cases h0 : 0 ≤ δ
  · have hx := hC δ ⟨h0, hδ.2.le⟩
    rw [htay δ, sub_zero, Real.norm_eq_abs] at hx
    exact hx
  · have hneg : -δ ∈ Set.Icc 0 r := ⟨by linarith, by linarith [hδ.1]⟩
    have hx := hC (-δ) hneg
    rw [htay (-δ), sub_zero, Real.norm_eq_abs] at hx
    change |f (-δ) - -3040 * (-δ) ^ 2| ≤ C * (-δ) ^ 4 at hx
    rw [show f (-δ) = f δ from L25_pairing_symmetry.2.2 δ, neg_sq,
      show (-δ) ^ 4 = δ ^ 4 by ring] at hx
    exact hx

/-- **Theorem (`thm:L25-residual-circle-eta-separation`).**
For `L(25, 4)` and `L(25, 9)`, the normalized relative residual-circle `η` germ
`Φ(δ) = relResEtaGerm 25 4 9 δ` satisfies `Φ(0) = 0`, `Φ'(0) = 0`, `Φ''(0) = -6080 ≠ 0`,
`Φ(δ) = -3040 δ² + O(δ⁴)` as `δ → 0`, and consequently `Φ(δ) ≠ 0` and
`η_{e^{iδ}}(D_{25,4}, 0) ≠ η_{e^{iδ}}(D_{25,9}, 0)` for all sufficiently small `δ ≠ 0`. -/
theorem L25_residual_circle_eta_separation :
    let q₁ := unitZMod 25 4 (by decide)
    let q₂ := unitZMod 25 9 (by decide)
    relResEtaGerm 25 4 9 0 = 0 ∧
      resEtaAtZero 25 q₁ 0 - resEtaAtZero 25 q₂ 0 = 0 ∧
      deriv (relResEtaGerm 25 4 9) 0 = 0 ∧
      iteratedDeriv 2 (relResEtaGerm 25 4 9) 0 = -6080 ∧
      iteratedDeriv 2 (relResEtaGerm 25 4 9) 0 ≠ 0 ∧
      ((fun δ : ℝ ↦ relResEtaGerm 25 4 9 δ - (-3040) * δ ^ 2) =O[nhds (0 : ℝ)]
        (fun δ : ℝ ↦ δ ^ 4)) ∧
      ∃ ε > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < ε →
        relResEtaGerm 25 4 9 δ ≠ 0 ∧ resEtaAtZero 25 q₁ δ ≠ resEtaAtZero 25 q₂ δ := by
  intro q₁ q₂
  have hq₁ : q₁.val.val = 4 := unitZMod_val_val (by decide) (by decide)
  have hq₂ : q₂.val.val = 9 := unitZMod_val_val (by decide) (by decide)
  have hsub0 : resEtaAtZero 25 q₁ 0 - resEtaAtZero 25 q₂ 0 = 0 := by
    rw [resEtaAtZero_sub_eq_relResEtaGerm (by decide) (by decide) q₁ q₂
      (by simpa [abs_zero] using div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 25)),
      hq₁, hq₂, L25_ordinary_eta_cancellation, Complex.ofReal_zero, mul_zero]
  have hO := relResEtaGerm_25_O_delta_pow4
  obtain ⟨C, hC_ev⟩ := isBigO_iff.mp hO
  rw [Metric.eventually_nhds_iff] at hC_ev
  obtain ⟨η, hη_pos, hη⟩ := hC_ev
  let ε : ℝ := min η (min (Real.pi / 25) (1 / (|C| + 1)))
  have hε_pos : 0 < ε :=
    lt_min hη_pos (lt_min (div_pos Real.pi_pos (by norm_num)) (by positivity))
  have hsmall : ∀ δ : ℝ, 0 < |δ| → |δ| < ε →
      relResEtaGerm 25 4 9 δ ≠ 0 ∧ resEtaAtZero 25 q₁ δ ≠ resEtaAtZero 25 q₂ δ := by
    intro δ hδ_pos hδ_lt
    have hδ_η : dist δ 0 < η := by
      simpa [Real.dist_eq, sub_zero] using hδ_lt.trans_le (min_le_left _ _)
    have hδ_rad : |δ| < Real.pi / 25 :=
      hδ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_inv : |δ| < 1 / (|C| + 1) :=
      hδ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hbd := hη hδ_η
    simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ δ ^ 4 by positivity)] at hbd
    have hC_pos : 0 < |C| + 1 := by positivity
    have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hδ_pos)
    have hδ_le_1 : |δ| ≤ 1 := hδ_inv.le.trans (div_le_one_of_le₀ (by linarith [abs_nonneg C])
      hC_pos.le)
    have hC_bound : C * δ ^ 2 < 3040 := by
      have h1 : C * δ ^ 2 ≤ |C| * |δ| ^ 2 := by
        rw [sq_abs]; exact mul_le_mul_of_nonneg_right (le_abs_self C) hδ2_pos.le
      have h2 : |C| * |δ| ^ 2 ≤ |C| * (1 / (|C| + 1)) := by
        calc |C| * |δ| ^ 2 = |C| * (|δ| * |δ|) := by ring
          _ ≤ |C| * (1 * (1 / (|C| + 1))) := by gcongr
          _ = |C| * (1 / (|C| + 1)) := by ring
      have h3 : |C| * (1 / (|C| + 1)) < 1 := by
        rw [mul_one_div, div_lt_one hC_pos]; linarith
      linarith
    have hneg : relResEtaGerm 25 4 9 δ < 0 := by
      have hup : relResEtaGerm 25 4 9 δ ≤ (-3040) * δ ^ 2 + C * δ ^ 4 :=
        by linarith [(abs_le.mp hbd).2]
      have hlt0 : (-3040) * δ ^ 2 + C * δ ^ 4 < 0 := by
        rw [show (-3040) * δ ^ 2 + C * δ ^ 4 = (C * δ ^ 2 - 3040) * δ ^ 2 by ring]
        exact mul_neg_of_neg_of_pos (by linarith) hδ2_pos
      linarith
    have hne : relResEtaGerm 25 4 9 δ ≠ 0 := hneg.ne
    refine ⟨hne, ?_⟩
    intro heq
    have hsub := resEtaAtZero_sub_eq_relResEtaGerm (by decide) (by decide) q₁ q₂ hδ_rad
    rw [heq, sub_self, hq₁, hq₂] at hsub
    have h0 := mul_eq_zero.mp hsub.symm
    rcases h0 with hk | hrel
    · exact donnellyFactor_ne_zero (by decide) hk
    · exact hne (Complex.ofReal_eq_zero.mp hrel)
  exact ⟨L25_ordinary_eta_cancellation, hsub0, L25_first_order_blindness,
    L25_exact_second_derivative, by rw [L25_exact_second_derivative]; norm_num, hO, ε, hε_pos,
    hsmall⟩

private lemma exists_coprime_multiple_finite_order_germ_ne_zero {P q₁ q₂ : ℕ}
    (hP3 : 3 ≤ P) {ε : ℝ} (hε : 0 < ε)
    (han : AnalyticOnNhd ℝ (relResEtaGerm P q₁ q₂) {δ : ℝ | |δ| < Real.pi / (P : ℝ)})
    (hf0 : relResEtaGerm P q₁ q₂ 0 = 0)
    (hd0 : deriv (relResEtaGerm P q₁ q₂) 0 = 0)
    (hdd0 : iteratedDeriv 2 (relResEtaGerm P q₁ q₂) 0 < 0) :
    ∃ M : ℕ, 3 ≤ M ∧ Nat.Coprime M P ∧ |Real.pi / (M : ℝ)| < min (Real.pi / (P : ℝ)) ε ∧
      relResEtaGerm P q₁ q₂ (Real.pi / (M : ℝ)) ≠ 0 := by
  have hP0 : 0 < P := by omega
  have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP0
  have hrad : 0 < Real.pi / (P : ℝ) := div_pos Real.pi_pos hPR
  have hslope : Filter.Tendsto (slope (deriv (relResEtaGerm P q₁ q₂)) 0)
      (nhdsWithin 0 {0}ᶜ) (nhds (iteratedDeriv 2 (relResEtaGerm P q₁ q₂) 0)) := by
    have hdf : DifferentiableAt ℝ (deriv (relResEtaGerm P q₁ q₂)) 0 :=
      (han 0 (by simpa [abs_zero] using hrad)).deriv.differentiableAt
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact hasDerivAt_iff_tendsto_slope.mp hdf.hasDerivAt
  have hneg_ev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), deriv (relResEtaGerm P q₁ q₂) t < 0 := by
    have hlt0 := hslope.eventually (Iio_mem_nhds hdd0)
    have hIoi : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) {0}ᶜ :=
      nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
    filter_upwards [hlt0.filter_mono hIoi, self_mem_nhdsWithin] with t hst ht0
    rwa [slope_def_field, hd0, sub_zero, sub_zero, div_lt_iff₀ (ht0 : 0 < t), zero_mul] at hst
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg_ev
  obtain ⟨η, hη_pos, hη⟩ := hneg_ev
  let ρ : ℝ := min η (min (Real.pi / (P : ℝ)) ε)
  have hρ_pos : 0 < ρ := lt_min hη_pos (lt_min hrad hε)
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.pi / ρ)
  let M : ℕ := (K + 1) * P + 1
  have hM_ge3 : 3 ≤ M := by
    have hP_ge : 3 ≤ (K + 1) * P := hP3.trans (Nat.le_mul_of_pos_left P (Nat.succ_pos K))
    omega
  have hcop : Nat.Coprime M P := by
    change Nat.Coprime ((K + 1) * P + 1) P
    rw [add_comm, mul_comm, Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left P
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_lt_M : (K : ℝ) < (M : ℝ) := by
    have hKP : (K : ℝ) < ((K + 1) * P : ℕ) := by
      have : K < (K + 1) * P := by
        calc K < K + 1 := Nat.lt_succ_self K
          _ ≤ (K + 1) * P := Nat.le_mul_of_pos_right _ hP0
      exact_mod_cast this
    have hM_gt : (((K + 1) * P : ℕ) : ℝ) < (M : ℝ) := by
      exact_mod_cast (by omega : (K + 1) * P < M)
    exact hKP.trans hM_gt
  have hδ_pos : 0 < Real.pi / (M : ℝ) := div_pos Real.pi_pos hMR
  have hδ_lt_ρ : Real.pi / (M : ℝ) < ρ := by
    rw [div_lt_iff₀ hMR]
    have := (div_lt_iff₀ hρ_pos).mp hK
    nlinarith [hρ_pos]
  have hδ_lt_η : Real.pi / (M : ℝ) < η := hδ_lt_ρ.trans_le (min_le_left _ _)
  have hδ_lt_rad : Real.pi / (M : ℝ) < Real.pi / (P : ℝ) :=
    hδ_lt_ρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lt_min : Real.pi / (M : ℝ) < min (Real.pi / (P : ℝ)) ε :=
    hδ_lt_ρ.trans_le (min_le_right _ _)
  have hcont : ContinuousOn (relResEtaGerm P q₁ q₂) (Set.Icc 0 (Real.pi / (M : ℝ))) :=
    fun y hy ↦ (han y (show |y| < Real.pi / (P : ℝ) by
      rw [abs_of_nonneg hy.1]; exact hy.2.trans_lt hδ_lt_rad)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (relResEtaGerm P q₁ q₂) (Set.Ioo 0 (Real.pi / (M : ℝ))) :=
    fun y hy ↦ (han y (show |y| < Real.pi / (P : ℝ) by
      rw [abs_of_nonneg hy.1.le]
      exact hy.2.trans hδ_lt_rad)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope_c⟩ := exists_deriv_eq_slope (relResEtaGerm P q₁ q₂) hδ_pos hcont hdiff
  have hc_neg : deriv (relResEtaGerm P q₁ q₂) c < 0 :=
    hη (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.1.le]; exact hc.2.trans hδ_lt_η) hc.1
  have hf_neg : relResEtaGerm P q₁ q₂ (Real.pi / (M : ℝ)) < 0 := by
    rw [hf0, sub_zero, sub_zero] at hslope_c
    rw [show relResEtaGerm P q₁ q₂ (Real.pi / (M : ℝ)) =
        deriv (relResEtaGerm P q₁ q₂) c * (Real.pi / (M : ℝ)) by
      rw [hslope_c]; field_simp [hδ_pos.ne']]
    exact mul_neg_of_neg_of_pos hc_neg hδ_pos
  exact ⟨M, hM_ge3, hcop, by rwa [abs_of_pos hδ_pos], hf_neg.ne⟩

/-- **Corollary (`§5.3`, Finite-order equivariant `η` separation for `L(25, 4)` vs `L(25, 9)`).**
There exists `M ≥ 3` coprime to `25` (`|π / M| < π / 25`) such that the residual-circle element
`g = exp(2πi / M) = exp(i π / M)^2 ∈ S¹_{res}` has finite order (dividing `M`) and satisfies
`η_{exp(i π / M)}(D_{25,4}, 0) ≠ η_{exp(i π / M)}(D_{25,9}, 0)`. -/
theorem L25_finite_order_eta_separation :
    let q₁ := unitZMod 25 4 (by decide)
    let q₂ := unitZMod 25 9 (by decide)
    ∃ M : ℕ, 3 ≤ M ∧ Nat.Coprime M 25 ∧ |Real.pi / (M : ℝ)| < Real.pi / 25 ∧
      IsOfFinOrder (Circle.exp (2 * Real.pi / (M : ℝ))) ∧
      Circle.exp (Real.pi / (M : ℝ)) ^ 2 = Circle.exp (2 * Real.pi / (M : ℝ)) ∧
      resEtaAtZero 25 q₁ (Real.pi / (M : ℝ)) ≠ resEtaAtZero 25 q₂ (Real.pi / (M : ℝ)) := by
  intro q₁ q₂
  have hdd0 : iteratedDeriv 2 (relResEtaGerm 25 4 9) 0 < 0 := by
    rw [L25_exact_second_derivative]; norm_num
  obtain ⟨M, hM3, hcop, hM_rad, hM_ne⟩ := exists_coprime_multiple_finite_order_germ_ne_zero
    (by decide : 3 ≤ 25) Real.pi_pos
    (analyticOnNhd_relResEtaGerm (by decide : 1 < 25) 4 9)
    L25_ordinary_eta_cancellation L25_first_order_blindness hdd0
  have hM_lt : |Real.pi / (M : ℝ)| < Real.pi / 25 := by
    simpa [Nat.cast_ofNat] using hM_rad.trans_le (min_le_left _ _)
  have hq₁ : q₁.val.val = 4 := unitZMod_val_val (by decide) (by decide)
  have hq₂ : q₂.val.val = 9 := unitZMod_val_val (by decide) (by decide)
  refine ⟨M, hM3, hcop, hM_lt, isOfFinOrder_circleExp_two_pi_div (by omega),
    (finiteCyclicGen_eq_sq_spinLift M).symm, ?_⟩
  intro heq
  have hsub := resEtaAtZero_sub_eq_relResEtaGerm (by decide) (by decide) q₁ q₂ hM_lt
  rw [heq, sub_self, hq₁, hq₂] at hsub
  rcases mul_eq_zero.mp hsub.symm with hk | hrel
  · exact donnellyFactor_ne_zero (by decide) hk
  · exact hM_ne (Complex.ofReal_eq_zero.mp hrel)

/-- **Theorem (`thm:residual-circle-rho-jet-separation`).**
For the canonical residual-circle spin lens-space packages `𝒴^{res}_{25,4}` and `𝒴^{res}_{25,9}`
(`ResidualCircleLensSpace.mkCanonical`) on `LensSpace3 25 q₁` and `LensSpace3 25 q₂`, the
normalized residual-circle rho germ `Y₁.normRho Y₂` vanishes at `δ = 0` together with its first
derivative, yet has second derivative `-6080` and remainder `O(δ⁴)`. -/
theorem residual_circle_rho_jet_separation :
    let q₁ := unitZMod 25 4 (by decide)
    let q₂ := unitZMod 25 9 (by decide)
    let Y₁ := ResidualCircleLensSpace.mkCanonical 25 (by decide) (by decide) q₁
    let Y₂ := ResidualCircleLensSpace.mkCanonical 25 (by decide) (by decide) q₂
    Y₁.normRho Y₂ 0 = 0 ∧
      deriv (fun δ : ℝ ↦ Y₁.normRho Y₂ δ) 0 = 0 ∧
      iteratedDeriv 2 (fun δ : ℝ ↦ Y₁.normRho Y₂ δ) 0 = (-6080 : ℂ) ∧
      ((fun δ : ℝ ↦ Y₁.normRho Y₂ δ - (-3040 : ℂ) * (δ : ℂ) ^ 2) =O[nhds (0 : ℝ)]
        (fun δ : ℝ ↦ δ ^ 4)) := by
  intro q₁ q₂ Y₁ Y₂
  have hq₁ : q₁.val.val = 4 := unitZMod_val_val (by decide) (by decide)
  have hq₂ : q₂.val.val = 9 := unitZMod_val_val (by decide) (by decide)
  have hfun : (fun δ : ℝ ↦ Y₁.normRho Y₂ δ) = normResRhoGerm 25 q₁ q₂ := rfl
  rw [hfun]
  have h0 : normResRhoGerm 25 q₁ q₂ 0 = 0 := by
    rw [normResRhoGerm_eq_relResEtaGerm (by decide) (by decide) q₁ q₂
      (by simpa [abs_zero] using div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 25)),
      hq₁, hq₂, L25_ordinary_eta_cancellation, Complex.ofReal_zero]
  have h1 : deriv (normResRhoGerm 25 q₁ q₂) 0 = 0 := by
    rw [deriv_normResRhoGerm_zero (by decide) (by decide) q₁ q₂, hq₁, hq₂,
      L25_first_order_blindness, Complex.ofReal_zero]
  have h2 : iteratedDeriv 2 (normResRhoGerm 25 q₁ q₂) 0 = (-6080 : ℂ) := by
    rw [iteratedDeriv_two_normResRhoGerm_zero (by decide) (by decide) q₁ q₂, hq₁, hq₂,
      L25_exact_second_derivative]
    norm_num
  have hO : (fun δ : ℝ ↦ normResRhoGerm 25 q₁ q₂ δ - (-3040 : ℂ) * (δ : ℂ) ^ 2) =O[nhds (0 : ℝ)]
      (fun δ : ℝ ↦ δ ^ 4) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp relResEtaGerm_25_O_delta_pow4
    have hev := normResRhoGerm_eventuallyEq (by decide) (by decide) q₁ q₂
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hev, hC] with δ hδ_eq hδ_bd
    rw [hδ_eq, hq₁, hq₂]
    have hcast : ((relResEtaGerm 25 4 9 δ : ℂ) - (-3040 : ℂ) * (δ : ℂ) ^ 2) =
        ((relResEtaGerm 25 4 9 δ - (-3040) * δ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real]
    exact hδ_bd
  exact ⟨h0, h1, h2, hO⟩

/-- **Corollary (`cor:finite-order-residual-circle-rho`).**
There exists `M ≥ 3` coprime to `25` (`|π / M| < π / 25`) with finite-order residual-circle
element `g = exp(2πi / M) = exp(i π / M)^2 ∈ S¹_{res}` separating `𝒴^{res}_{25,4}` and
`𝒴^{res}_{25,9}` via `Y₁.normRho Y₂`. -/
theorem finite_order_residual_circle_rho :
    let q₁ := unitZMod 25 4 (by decide)
    let q₂ := unitZMod 25 9 (by decide)
    let Y₁ := ResidualCircleLensSpace.mkCanonical 25 (by decide) (by decide) q₁
    let Y₂ := ResidualCircleLensSpace.mkCanonical 25 (by decide) (by decide) q₂
    ∃ M : ℕ, 3 ≤ M ∧ Nat.Coprime M 25 ∧ |Real.pi / (M : ℝ)| < Real.pi / 25 ∧
      IsOfFinOrder (Circle.exp (2 * Real.pi / (M : ℝ))) ∧
      Y₁.normRho Y₂ (Real.pi / (M : ℝ)) ≠ 0 := by
  intro q₁ q₂ Y₁ Y₂
  obtain ⟨M, hM3, hcop, hM_rad, hM_fin, _, hM_eta⟩ := L25_finite_order_eta_separation
  refine ⟨M, hM3, hcop, hM_rad, hM_fin, ?_⟩
  change normResRhoGerm 25 q₁ q₂ (Real.pi / (M : ℝ)) ≠ 0
  rw [normResRhoGerm_def]
  exact mul_ne_zero (inv_ne_zero (donnellyFactor_ne_zero (by decide))) (sub_ne_zero.mpr hM_eta)

/-! ### 3. Square-family separation, finite-cyclic pairing, and Main Theorem (`§5.6–5.7`) -/

/-- Coprimality `Nat.Coprime (ℓ - 1) (ℓ^2)` for `1 ≤ ℓ`. -/
theorem coprime_sub_one_sq {l : ℕ} (hl : 1 ≤ l) : Nat.Coprime (l - 1) (l ^ 2) := by
  rw [Nat.coprime_pow_right_iff (by decide : 0 < 2)]
  refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpl hpa ↦ ?_)
  rw [← Nat.sub_add_cancel hl] at hpl
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpa).mpr hpl)

/-- Coprimality `Nat.Coprime (2ℓ - 1) (ℓ^2)` for `1 ≤ ℓ`. -/
theorem coprime_two_mul_sub_one_sq {l : ℕ} (hl : 1 ≤ l) : Nat.Coprime (2 * l - 1) (l ^ 2) := by
  rw [Nat.coprime_pow_right_iff (by decide : 0 < 2)]
  refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpl hpa ↦ ?_)
  have h2l : p ∣ 2 * l := dvd_mul_of_dvd_right hpl 2
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * l)] at h2l
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpa).mpr h2l)

/-- **Corollary (`cor:square-family-rho-separation-final`).**
For every odd integer `ℓ ≥ 5` with `P = ℓ²`, `q₁ = ℓ - 1`, `q₂ = 2ℓ - 1`, the pair
`L(ℓ², ℓ - 1)` and `L(ℓ², 2ℓ - 1)` has vanishing ordinary `η` difference and vanishing first
residual derivative at `0`, exact nonzero second derivative `C_ℓ < 0`, and a finite-order
element `exp(2πi / M) = exp(i π / M)^2 ∈ S¹_{res}` (`M ≥ 3` coprime to `ℓ²`, `|π / M| < π / ℓ²`)
separating `resEtaAtZero`. -/
theorem square_family_rho_separation_final {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    let u₁ := unitZMod (l ^ 2) (l - 1) (coprime_sub_one_sq (by omega))
    let u₂ := unitZMod (l ^ 2) (2 * l - 1) (coprime_two_mul_sub_one_sq (by omega))
    resEtaAtZero (l ^ 2) u₁ 0 - resEtaAtZero (l ^ 2) u₂ 0 = 0 ∧
      relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) 0 = 0 ∧
      deriv (normResRhoGerm (l ^ 2) u₁ u₂) 0 = 0 ∧
      deriv (relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1)) 0 = 0 ∧
      iteratedDeriv 2 (normResRhoGerm (l ^ 2) u₁ u₂) 0 = (sqCoeffFormula l : ℂ) ∧
      iteratedDeriv 2 (relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1)) 0 = (sqCoeffFormula l : ℝ) ∧
      (sqCoeffFormula l : ℝ) < 0 ∧
      (sqCoeffFormula l : ℝ) ≠ 0 ∧
      ∃ M : ℕ, 3 ≤ M ∧ Nat.Coprime M (l ^ 2) ∧ |Real.pi / (M : ℝ)| < Real.pi / ((l ^ 2 : ℕ) : ℝ) ∧
        IsOfFinOrder (Circle.exp (2 * Real.pi / (M : ℝ))) ∧
        Circle.exp (Real.pi / (M : ℝ)) ^ 2 = Circle.exp (2 * Real.pi / (M : ℝ)) ∧
        resEtaAtZero (l ^ 2) u₁ (Real.pi / (M : ℝ)) ≠
          resEtaAtZero (l ^ 2) u₂ (Real.pi / (M : ℝ)) := by
  intro u₁ u₂
  have hP_odd : Odd (l ^ 2) := hl_odd.pow
  have hP3 : 3 ≤ l ^ 2 := by nlinarith
  have hlt1 : l - 1 < l ^ 2 := by have := Nat.sub_le l 1; nlinarith
  have hlt2 : 2 * l - 1 < l ^ 2 := by have := Nat.sub_le (2 * l) 1; nlinarith
  have hu₁ : u₁.val.val = l - 1 := unitZMod_val_val _ hlt1
  have hu₂ : u₂.val.val = 2 * l - 1 := unitZMod_val_val _ hlt2
  have hred := square_family_rho_germ_reduction hl_odd hl
  have hlt := square_family_second_deriv_lt_zero hl_odd hl
  have hP0 : (0 : ℝ) < ((l ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hsub0 : resEtaAtZero (l ^ 2) u₁ 0 - resEtaAtZero (l ^ 2) u₂ 0 = 0 := by
    rw [resEtaAtZero_sub_eq_relResEtaGerm hP_odd hP3 u₁ u₂
      (by simpa [abs_zero] using div_pos Real.pi_pos hP0),
      hu₁, hu₂, hred.1, Complex.ofReal_zero, mul_zero]
  have hd1_rho : deriv (normResRhoGerm (l ^ 2) u₁ u₂) 0 = 0 := by
    rw [deriv_normResRhoGerm_zero hP_odd hP3 u₁ u₂, hu₁, hu₂, hred.2.1, Complex.ofReal_zero]
  have hd2_rho : iteratedDeriv 2 (normResRhoGerm (l ^ 2) u₁ u₂) 0 = (sqCoeffFormula l : ℂ) := by
    rw [iteratedDeriv_two_normResRhoGerm_zero hP_odd hP3 u₁ u₂, hu₁, hu₂, hred.2.2,
      Complex.ofReal_ratCast]
  obtain ⟨M, hM3, hcop, hM_min, hM_ne⟩ := exists_coprime_multiple_finite_order_germ_ne_zero
    hP3 Real.pi_pos
    (analyticOnNhd_relResEtaGerm (by nlinarith : 1 < l ^ 2) (l - 1) (2 * l - 1))
    hred.1 hred.2.1 hlt.1
  have hM_rad : |Real.pi / (M : ℝ)| < Real.pi / ((l ^ 2 : ℕ) : ℝ) :=
    hM_min.trans_le (min_le_left _ _)
  have hsep_M : resEtaAtZero (l ^ 2) u₁ (Real.pi / (M : ℝ)) ≠
      resEtaAtZero (l ^ 2) u₂ (Real.pi / (M : ℝ)) := by
    intro heq
    have hsub := resEtaAtZero_sub_eq_relResEtaGerm hP_odd hP3 u₁ u₂ hM_rad
    rw [heq, sub_self, hu₁, hu₂] at hsub
    rcases mul_eq_zero.mp hsub.symm with hk | hrel
    · exact donnellyFactor_ne_zero (by positivity) hk
    · exact hM_ne (Complex.ofReal_eq_zero.mp hrel)
  exact ⟨hsub0, hred.1, hd1_rho, hred.2.1, hd2_rho, hred.2.2,
    by exact_mod_cast sqCoeffFormula_lt_zero hl, by exact_mod_cast sqCoeffFormula_ne_zero hl,
    M, hM3, hcop, hM_rad, isOfFinOrder_circleExp_two_pi_div (by omega),
    (finiteCyclicGen_eq_sq_spinLift M).symm, hsep_M⟩

/-- **Theorem (`thm:finite-cyclic-secondary-separation`).**
For every odd integer `ℓ ≥ 5`, there exists `M ≥ 3` coprime to `ℓ²` such that the finite cyclic
subgroup `G_M = finiteCyclicSubgroup M = ⟨exp(2πi / M)⟩ ⊂ S¹_{res}` is pole-free across all
`h ∈ G_M`, has normalized equivariant rho class function `finiteCyclicNormRho (ℓ²) u₁ u₂ M ≠ 0`,
and takes value `Φ_ℓ(π / M) ≠ 0` at `g_M = exp(2πi / M)`. -/
theorem finite_cyclic_secondary_separation {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    let u₁ := unitZMod (l ^ 2) (l - 1) (coprime_sub_one_sq (by omega))
    let u₂ := unitZMod (l ^ 2) (2 * l - 1) (coprime_two_mul_sub_one_sq (by omega))
    ∃ M : ℕ, 3 ≤ M ∧ Nat.Coprime M (l ^ 2) ∧ Finite (finiteCyclicSubgroup M) ∧
      (∀ h : finiteCyclicSubgroup M,
        finiteCyclicNormRho (l ^ 2) u₁ u₂ M h =
          (relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) (Complex.arg ((h : Circle) : ℂ) / 2) : ℂ)) ∧
      finiteCyclicNormRho (l ^ 2) u₁ u₂ M ≠ 0 ∧
      finiteCyclicNormRho (l ^ 2) u₁ u₂ M (finiteCyclicGen M) =
        (relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) (Real.pi / (M : ℝ)) : ℂ) ∧
      finiteCyclicNormRho (l ^ 2) u₁ u₂ M (finiteCyclicGen M) ≠ 0 := by
  intro u₁ u₂
  have hP_odd : Odd (l ^ 2) := hl_odd.pow
  have hP3 : 3 ≤ l ^ 2 := by nlinarith
  have hlt1 : l - 1 < l ^ 2 := by have := Nat.sub_le l 1; nlinarith
  have hlt2 : 2 * l - 1 < l ^ 2 := by have := Nat.sub_le (2 * l) 1; nlinarith
  have hu₁ : u₁.val.val = l - 1 := unitZMod_val_val _ hlt1
  have hu₂ : u₂.val.val = 2 * l - 1 := unitZMod_val_val _ hlt2
  have hred := square_family_rho_germ_reduction hl_odd hl
  have hlt := square_family_second_deriv_lt_zero hl_odd hl
  obtain ⟨M, hM3, hcop, hM_min, hM_ne⟩ := exists_coprime_multiple_finite_order_germ_ne_zero
    hP3 Real.pi_pos
    (analyticOnNhd_relResEtaGerm (by nlinarith : 1 < l ^ 2) (l - 1) (2 * l - 1))
    hred.1 hred.2.1 hlt.1
  have hM_rad : |Real.pi / (M : ℝ)| < Real.pi / ((l ^ 2 : ℕ) : ℝ) :=
    hM_min.trans_le (min_le_left _ _)
  have hpole : ∀ h : finiteCyclicSubgroup M,
      finiteCyclicNormRho (l ^ 2) u₁ u₂ M h =
        (relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) (Complex.arg ((h : Circle) : ℂ) / 2) : ℂ) :=
    fun h ↦ by
      rw [finiteCyclicNormRho_eq_relResEtaGerm hP_odd hP3 hM3 hcop u₁ u₂ h, hu₁, hu₂]
  have hval : finiteCyclicNormRho (l ^ 2) u₁ u₂ M (finiteCyclicGen M) =
      (relResEtaGerm (l ^ 2) (l - 1) (2 * l - 1) (Real.pi / (M : ℝ)) : ℂ) := by
    rw [finiteCyclicNormRho_gen_eq hM3 u₁ u₂,
      normResRhoGerm_eq_relResEtaGerm hP_odd hP3 u₁ u₂ hM_rad, hu₁, hu₂]
  have hval_ne : finiteCyclicNormRho (l ^ 2) u₁ u₂ M (finiteCyclicGen M) ≠ 0 := by
    rw [hval]
    exact Complex.ofReal_ne_zero.mpr hM_ne
  have hfn_ne : finiteCyclicNormRho (l ^ 2) u₁ u₂ M ≠ 0 := fun h0 ↦
    hval_ne (by rw [h0]; rfl)
  exact ⟨M, hM3, hcop, finite_finiteCyclicSubgroup (by omega), hpole, hfn_ne, hval, hval_ne⟩

/-- **Corollary (`cor:nonzero-finite-order-trace-pairing`).**
For every odd integer `ℓ ≥ 5`, there exist `M ≥ 3` coprime to `ℓ²` with
`Finite (finiteCyclicSubgroup M)` and an element `g ∈ finiteCyclicSubgroup M` whose evaluation
pairing on `finiteCyclicNormRho` is nonzero. -/
theorem nonzero_finite_order_trace_pairing {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    let u₁ := unitZMod (l ^ 2) (l - 1) (coprime_sub_one_sq (by omega))
    let u₂ := unitZMod (l ^ 2) (2 * l - 1) (coprime_two_mul_sub_one_sq (by omega))
    ∃ M : ℕ, 3 ≤ M ∧ Nat.Coprime M (l ^ 2) ∧ Finite (finiteCyclicSubgroup M) ∧
      ∃ g : finiteCyclicSubgroup M,
        evalPairing g (finiteCyclicNormRho (l ^ 2) u₁ u₂ M) ≠ 0 := by
  intro u₁ u₂
  obtain ⟨M, hM3, hcop, hM_fin, _, _, _, hval_ne⟩ := finite_cyclic_secondary_separation hl_odd hl
  exact ⟨M, hM3, hcop, hM_fin, finiteCyclicGen M, by rw [evalPairing_apply]; exact hval_ne⟩

open scoped Manifold ContDiff in
/-- **Main Theorem (`thm:main-residual-circle-second-jet`).**
For every odd integer `ℓ ≥ 5`, let `P = ℓ²`, `q₁ = ℓ - 1`, `q₂ = 2ℓ - 1`, and construct the
canonical residual-circle spin lens-space packages
`Y₁ = ResidualCircleLensSpace.mkCanonical P ... u₁` and
`Y₂ = ResidualCircleLensSpace.mkCanonical P ... u₂` on `LensSpace3 P u₁` and `LensSpace3 P u₂`
equipped with their analytic `3`-manifold structures, unique odd-`P` spin-deck lifts
`oddSpinDeckGen P`, residual coordinate-circle actions `Yᵢ.circleAct = coordCircleAct`,
spherical Dirac eigenspaces `Yᵢ.posEigenspace`/`negEigenspace`, and `T²`-equivariant `η`
characters `Yᵢ.t2Eta` (matched by `Yᵢ.etaCont` via `spin_fourier_character_formula`). Then:
1. Both `Y₁.manifold` and `Y₂.manifold` are analytic `3`-manifolds with equivariant actions
   (`Yᵢ.circleAct 1 = id`), spin lifts `Yᵢ.spinDeckGen = oddSpinDeckGen P`, Dirac characters
   matching `shellCharPos`/`shellCharNeg`, and holomorphic continuations `Yᵢ.etaCont` agreeing
   with `Yᵢ.t2Eta (Circle.exp δ) 1 s` on `6 < s.re`.
2. At `δ = 0`: `Y₁.etaAtZero 0 - Y₂.etaAtZero 0 = 0`, `Y₁.normRho Y₂ 0 = 0`, and `Φ_ℓ(0) = 0`.
3. First residual derivative vanishes: `deriv (Y₁.normRho Y₂) 0 = 0` and `Φ_ℓ'(0) = 0`.
4. Second residual derivative equals
   `C_ℓ = - (ℓ² (ℓ - 1)² (ℓ + 1) (11ℓ² + 20ℓ + 81)) / 180 < 0` (nonzero for all odd `ℓ ≥ 5`),
   with `C₅ = -6080` for `L(25, 4)` and `L(25, 9)`.
5. There exists `M ≥ 3` coprime to `ℓ²` such that `g_M = exp(2πi / M) = exp(i π / M)^2 ∈ S¹_{res}`
   has finite order, yields a finite pole-free cyclic subgroup `G_M`, and satisfies
   `Y₁.etaAtZero (π / M) ≠ Y₂.etaAtZero (π / M)` and `Y₁.normRho Y₂ (π / M) ≠ 0`
   (matching `finiteCyclicNormRho (ℓ²) u₁ u₂ M (finiteCyclicGen M) ≠ 0`). -/
theorem main_residual_circle_second_jet_separation {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    let P := l ^ 2
    have : NeZero P := ⟨by positivity⟩
    let u₁ := unitZMod P (l - 1) (coprime_sub_one_sq (by omega))
    let u₂ := unitZMod P (2 * l - 1) (coprime_two_mul_sub_one_sq (by omega))
    let Y₁ := ResidualCircleLensSpace.mkCanonical P hl_odd.pow (by dsimp only [P]; nlinarith) u₁
    let Y₂ := ResidualCircleLensSpace.mkCanonical P hl_odd.pow (by dsimp only [P]; nlinarith) u₂
    (IsManifold (𝓡 3) ω Y₁.manifold ∧ IsManifold (𝓡 3) ω Y₂.manifold) ∧
      ((∀ y, Y₁.circleAct 1 y = y) ∧ (∀ y, Y₂.circleAct 1 y = y) ∧
        Y₁.spinDeckGen = oddSpinDeckGen P ∧ Y₂.spinDeckGen = oddSpinDeckGen P) ∧
      ((∀ k : ℕ, spinFourierChar (Y₁.posSpin2Rep k) = shellCharPos P u₁ k ∧
          spinFourierChar (Y₂.posSpin2Rep k) = shellCharPos P u₂ k) ∧
        (∀ δ : ℝ, |δ| < Real.pi / (P : ℝ) →
          AnalyticOnNhd ℂ (Y₁.etaCont δ) {s : ℂ | -1 < s.re} ∧
          AnalyticOnNhd ℂ (Y₂.etaCont δ) {s : ℂ | -1 < s.re} ∧
          ∀ s : ℂ, 6 < s.re →
            Y₁.etaCont δ s = Y₁.t2Eta (Circle.exp δ) 1 s ∧
            Y₂.etaCont δ s = Y₂.t2Eta (Circle.exp δ) 1 s)) ∧
      (Y₁.etaAtZero 0 - Y₂.etaAtZero 0 = 0 ∧
        Y₁.normRho Y₂ 0 = 0 ∧
        relResEtaGerm P (l - 1) (2 * l - 1) 0 = 0) ∧
      (deriv (fun δ : ℝ ↦ Y₁.normRho Y₂ δ) 0 = 0 ∧
        deriv (relResEtaGerm P (l - 1) (2 * l - 1)) 0 = 0) ∧
      (iteratedDeriv 2 (relResEtaGerm P (l - 1) (2 * l - 1)) 0 =
          -(((l : ℝ) ^ 2 * ((l : ℝ) - 1) ^ 2 * ((l : ℝ) + 1) *
            (11 * (l : ℝ) ^ 2 + 20 * (l : ℝ) + 81)) / 180) ∧
        iteratedDeriv 2 (fun δ : ℝ ↦ Y₁.normRho Y₂ δ) 0 =
          -(((l : ℂ) ^ 2 * ((l : ℂ) - 1) ^ 2 * ((l : ℂ) + 1) *
            (11 * (l : ℂ) ^ 2 + 20 * (l : ℂ) + 81)) / 180) ∧
        iteratedDeriv 2 (relResEtaGerm P (l - 1) (2 * l - 1)) 0 < 0 ∧
        iteratedDeriv 2 (fun δ : ℝ ↦ Y₁.normRho Y₂ δ) 0 ≠ 0 ∧
        iteratedDeriv 2 (relResEtaGerm 25 4 9) 0 = -6080) ∧
      (∃ M : ℕ, 3 ≤ M ∧ Nat.Coprime M P ∧ Finite (finiteCyclicSubgroup M) ∧
        IsOfFinOrder (Circle.exp (2 * Real.pi / (M : ℝ))) ∧
        Circle.exp (Real.pi / (M : ℝ)) ^ 2 = Circle.exp (2 * Real.pi / (M : ℝ)) ∧
        Y₁.etaAtZero (Real.pi / (M : ℝ)) ≠ Y₂.etaAtZero (Real.pi / (M : ℝ)) ∧
        Y₁.normRho Y₂ (Real.pi / (M : ℝ)) ≠ 0 ∧
        finiteCyclicNormRho P u₁ u₂ M (finiteCyclicGen M) ≠ 0) := by
  intro P _ u₁ u₂ Y₁ Y₂
  have hP_odd : Odd P := hl_odd.pow
  have hP3 : 3 ≤ P := by dsimp only [P]; nlinarith
  have hlt1 : l - 1 < P := by have := Nat.sub_le l 1; dsimp [P]; nlinarith
  have hu₁ : u₁.val.val = l - 1 := unitZMod_val_val _ hlt1
  have hlt2 : 2 * l - 1 < P := by have := Nat.sub_le (2 * l) 1; dsimp [P]; nlinarith
  have hu₂ : u₂.val.val = 2 * l - 1 := unitZMod_val_val _ hlt2
  have hsep := square_family_rho_separation_final hl_odd hl
  rcases hsep with
    ⟨hsub0, hrel0, hd1_rho, hd1_rel, hd2_rho, hd2_rel, hC_lt, hC_ne, M, hM3, hcop, hM_rad,
      hM_fin, hM_sq, hM_sep⟩
  have hrho_fun : (fun δ : ℝ ↦ Y₁.normRho Y₂ δ) = normResRhoGerm P u₁ u₂ := rfl
  have hrho0 : Y₁.normRho Y₂ 0 = 0 := by
    have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by positivity)
    rw [congrFun hrho_fun 0, normResRhoGerm_eq_relResEtaGerm hP_odd hP3 u₁ u₂
      (by simpa [abs_zero] using div_pos Real.pi_pos hP0), hu₁, hu₂, hrel0, Complex.ofReal_zero]
  have hC_real : (sqCoeffFormula l : ℝ) =
      -(((l : ℝ) ^ 2 * ((l : ℝ) - 1) ^ 2 * ((l : ℝ) + 1) *
        (11 * (l : ℝ) ^ 2 + 20 * (l : ℝ) + 81)) / 180) := by
    rw [sqCoeffFormula_def]; push_cast; ring
  have hC_cplx : (sqCoeffFormula l : ℂ) =
      -(((l : ℂ) ^ 2 * ((l : ℂ) - 1) ^ 2 * ((l : ℂ) + 1) *
        (11 * (l : ℂ) ^ 2 + 20 * (l : ℂ) + 81)) / 180) := by
    rw [sqCoeffFormula_def]; push_cast; ring
  have hrho_M_ne : Y₁.normRho Y₂ (Real.pi / (M : ℝ)) ≠ 0 := by
    change normResRhoGerm P u₁ u₂ (Real.pi / (M : ℝ)) ≠ 0
    rw [normResRhoGerm_def]
    exact mul_ne_zero (inv_ne_zero (donnellyFactor_ne_zero (by positivity)))
      (sub_ne_zero.mpr hM_sep)
  have hfc_M_ne : finiteCyclicNormRho P u₁ u₂ M (finiteCyclicGen M) ≠ 0 := by
    rwa [finiteCyclicNormRho_gen_eq hM3 u₁ u₂]
  have hgeom : (∀ y, Y₁.circleAct 1 y = y) ∧ (∀ y, Y₂.circleAct 1 y = y) ∧
      Y₁.spinDeckGen = oddSpinDeckGen P ∧ Y₂.spinDeckGen = oddSpinDeckGen P :=
    ⟨coordCircleAct_one P u₁, coordCircleAct_one P u₂, Y₁.spinDeckGen_eq, Y₂.spinDeckGen_eq⟩
  have hspec : (∀ k : ℕ, spinFourierChar (Y₁.posSpin2Rep k) = shellCharPos P u₁ k ∧
        spinFourierChar (Y₂.posSpin2Rep k) = shellCharPos P u₂ k) ∧
      (∀ δ : ℝ, |δ| < Real.pi / (P : ℝ) →
        AnalyticOnNhd ℂ (Y₁.etaCont δ) {s : ℂ | -1 < s.re} ∧
        AnalyticOnNhd ℂ (Y₂.etaCont δ) {s : ℂ | -1 < s.re} ∧
        ∀ s : ℂ, 6 < s.re →
          Y₁.etaCont δ s = Y₁.t2Eta (Circle.exp δ) 1 s ∧
          Y₂.etaCont δ s = Y₂.t2Eta (Circle.exp δ) 1 s) := by
    refine ⟨fun k ↦ ⟨(spin_fourier_character_formula P hP_odd u₁ k).2.2.2.2.1,
        (spin_fourier_character_formula P hP_odd u₂ k).2.2.2.2.1⟩, fun δ hδ ↦ ?_⟩
    obtain ⟨ha1, hm1⟩ := Y₁.etaCont_matches_t2Eta hδ
    obtain ⟨ha2, hm2⟩ := Y₂.etaCont_matches_t2Eta hδ
    exact ⟨ha1, ha2, fun s hs ↦ ⟨hm1 s hs, hm2 s hs⟩⟩
  refine ⟨⟨Y₁.manifoldStructure, Y₂.manifoldStructure⟩, hgeom, hspec,
    ⟨hsub0, hrho0, hrel0⟩, ⟨?_, hd1_rel⟩, ⟨?_, ?_, ?_, ?_, L25_exact_second_derivative⟩,
    M, hM3, hcop, finite_finiteCyclicSubgroup (by omega), hM_fin, hM_sq, hM_sep, hrho_M_ne,
    hfc_M_ne⟩
  · change deriv (normResRhoGerm P u₁ u₂) 0 = 0; exact hd1_rho
  · rw [hd2_rel, hC_real]
  · change iteratedDeriv 2 (normResRhoGerm P u₁ u₂) 0 = _; rw [hd2_rho, hC_cplx]
  · rw [hd2_rel]; exact hC_lt
  · change iteratedDeriv 2 (normResRhoGerm P u₁ u₂) 0 ≠ 0
    rw [hd2_rho]; exact Rat.cast_ne_zero.mpr (sqCoeffFormula_ne_zero hl)

end Papers.arxiv_2606_06403
