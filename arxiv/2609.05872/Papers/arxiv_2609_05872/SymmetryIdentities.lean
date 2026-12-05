module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhe Liu, "An Algebraic Proof of
   Gauge-Fixing Independence", arXiv:2609.05872 (v1), https://arxiv.org/abs/2609.05872. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05872.WickExpectation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Faddeev--Popov Action, Gauge Invariance, and Integration-by-Parts Identities

Formalizes Example 3.9, Definition 4.1, Proposition 4.5, and Proposition 4.7 of Jiuhe Liu,
"An Algebraic Proof of Gauge-Fixing Independence" (`arXiv:2609.05872v1`):

* Filtration continuity and monomial-reduction principles for `wickExpectation` and
  `LaurentPowerSeries`;
* Example 3.9: the formal Faddeev--Popov action $\frac{i}{h} S$, its interaction projection
  $\frac{i}{h} S_{\mathrm{int}} \in F_1$, well-definedness of
  $\exp(\frac{i}{h} S_{\mathrm{int}}) \in F_0$, and leading-order evaluation / invertibility of
  $\langle \exp(\frac{i}{h} S_{\mathrm{int}}) g_0 \rangle_{B, P} = g_0(0) + O(h)$;
* Section 4 Lie algebra structure constants (`IsUnimodularLieStructure`), formal vector-field
  $\mathfrak{g}$-actions (`IsFormalLieAction`), and Definition 4.1 invariant functions and densities
  (`IsInvariantSeries`, `IsInvariantDensity`);
* Proposition 4.5 (`wickExpectation_partialX_ibp`) and Proposition 4.7
  (`wickExpectation_invariantDensity_ibp`), the formal integration-by-parts identities under
  $\langle \cdot \rangle_{B, P}$.

## Main declarations

* `wickExpectation_mem_filtrationSubmodule`, `eq_of_monomial_laurent`,
  `wickExpectation_eq_zero_of_monomial`: filtration preservation and monomial reduction.
* `faddeevPopovOp`, `iOverHFaddeevPopovAction`, `iOverHFaddeevPopovIntAction`,
  `iOverHFaddeevPopovIntAction_mem_filtrationSubmodule_one`,
  `isUnit_wickExpectation_exp_mul`: Example 3.9 formal Faddeev--Popov setup and unit criterion.
* `IsFormalPowerSeriesInX`, `IsUnimodularLieStructure`, `IsFormalLieAction`,
  `IsInvariantSeries`, `IsInvariantDensity`: Definition 4.1 formal symmetry predicates.
* `wickExpectation_partialX_ibp`: Proposition 4.5 coordinate integration-by-parts identity.
* `wickExpectation_invariantDensity_ibp`: Proposition 4.7 invariant-density integration by parts.

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Example 3.9 (lines 332--376), Definition 4.1 (lines 380--398), Proposition 4.5 (lines 449--479),
  and Proposition 4.7 (lines 489--506) of `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators
open FormalBRSTSeries

section FiltrationAndMonomialReduction

variable {A : Type*} [CommRing A] {n m : ℕ}

/-- Every element `g : FormalBRSTSeries A n m` lies in `filtrationSubmodule (minDeg g)`. -/
theorem self_mem_filtrationSubmodule_minDeg (g : FormalBRSTSeries A n m) :
    g ∈ filtrationSubmodule (minDeg g) := by
  rw [mem_filtrationSubmodule_iff]
  exact fun _ hne ↦ minDeg_le hne

/-- Finite sum of monomials of `θ` up to bosonic degree `d`. -/
noncomputable def truncSeries (d : ℤ) (θ : FormalBRSTSeries A n m) : FormalBRSTSeries A n m :=
  ∑ idx ∈ (θ.finite_deg d).toFinset, monomial idx (θ.coeff idx)

theorem truncSeries_def (d : ℤ) (θ : FormalBRSTSeries A n m) :
    truncSeries d θ = ∑ idx ∈ (θ.finite_deg d).toFinset, monomial idx (θ.coeff idx) := by rfl

/-- Subtracting `truncSeries d θ` from `θ` leaves a remainder in `filtrationSubmodule (d + 1)`. -/
theorem sub_truncSeries_mem_filtrationSubmodule (d : ℤ) (θ : FormalBRSTSeries A n m) :
    θ - truncSeries d θ ∈ filtrationSubmodule (d + 1) := by
  rw [mem_filtrationSubmodule_iff]
  intro j hne
  by_contra hlt
  push Not at hlt
  apply hne
  rw [sub_coeff, truncSeries, sum_coeff]
  by_cases hj0 : θ.coeff j = 0
  · rw [hj0, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    by_cases hij : j = idx
    · subst hij; simp [hj0]
    · exact monomial_coeff_of_ne hij _
  · have hmem : j ∈ (θ.finite_deg d).toFinset :=
      (θ.finite_deg d).mem_toFinset.mpr ⟨hj0, by omega⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro idx _ hne_idx
      exact monomial_coeff_of_ne hne_idx.symm _
    · intro hnot
      exact False.elim (hnot hmem)

/-- In `LaurentPowerSeries A`, membership in `filtrationSubmodule (2 * γ + 1)` forces the
$h^\gamma$-coefficient to vanish. -/
theorem laurentCoeff_eq_zero_of_mem_filtrationSubmodule {f : LaurentPowerSeries A} {γ : ℤ}
    (hf : f ∈ filtrationSubmodule (2 * γ + 1)) :
    laurentCoeff f γ = 0 := by
  rw [laurentCoeff_def]
  by_cases h0 : f.coeff (γ, 0) = 0
  · simp [h0]
  · exfalso
    have hdeg := mem_filtrationSubmodule_iff.mp hf (γ, 0) h0
    rw [bosonDeg_single_h] at hdeg
    omega

/-- Monomial reduction principle for additive maps into `LaurentPowerSeries A` that vanish at each
Laurent degree on sufficiently deep filtration submodules. -/
theorem eq_of_monomial_laurent
    (Φ₁ Φ₂ : FormalBRSTSeries A n m →+ LaurentPowerSeries A) (s : ℤ)
    (hfilt₁ : ∀ (γ : ℤ) {r : FormalBRSTSeries A n m},
      r ∈ filtrationSubmodule (2 * γ + s + 1) → laurentCoeff (Φ₁ r) γ = 0)
    (hfilt₂ : ∀ (γ : ℤ) {r : FormalBRSTSeries A n m},
      r ∈ filtrationSubmodule (2 * γ + s + 1) → laurentCoeff (Φ₂ r) γ = 0)
    (hmonom : ∀ (idx : BosonIndex n m) (u : GhostAlgebra A m),
      Φ₁ (monomial idx u) = Φ₂ (monomial idx u))
    (θ : FormalBRSTSeries A n m) :
    Φ₁ θ = Φ₂ θ := by
  ext γ
  let d : ℤ := 2 * γ + s
  have hsplit : θ = truncSeries d θ + (θ - truncSeries d θ) := by abel
  have htrunc : Φ₁ (truncSeries d θ) = Φ₂ (truncSeries d θ) := by
    unfold truncSeries
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ hmonom idx (θ.coeff idx)
  have hrem : θ - truncSeries d θ ∈ filtrationSubmodule (2 * γ + s + 1) :=
    sub_truncSeries_mem_filtrationSubmodule d θ
  rw [hsplit, map_add, map_add, laurentCoeff_add, laurentCoeff_add, htrunc,
    hfilt₁ γ hrem, hfilt₂ γ hrem]

/-- `coordsToFinsupp` is a left inverse to `finsuppCoords`. -/
theorem coordsToFinsupp_finsuppCoords {d : ℕ} (β : Fin d →₀ ℕ) :
    coordsToFinsupp (finsuppCoords β) = β := by
  ext k
  rw [coordsToFinsupp_apply, card_filter_finsuppCoords]

end FiltrationAndMonomialReduction

section WickFiltrationAndHelpers

variable {A : Type*} [CommRing A] [Algebra ℂ A] {n m : ℕ}

/-- The scalar $\frac{1}{2} \in B$ in a commutative $\mathbb{C}$-algebra $B$. -/
noncomputable def halfCoeff (B : Type*) [CommRing B] [Algebra ℂ B] : B :=
  algebraMap ℂ B (2⁻¹ : ℂ)

theorem halfCoeff_def : halfCoeff A = algebraMap ℂ A (2⁻¹ : ℂ) := by rfl

@[simp]
theorem two_mul_halfCoeff : 2 * halfCoeff A = 1 := by
  rw [halfCoeff_def, ← map_ofNat (algebraMap ℂ A) 2, ← map_mul]
  norm_num

@[simp]
theorem halfCoeff_mul_two : halfCoeff A * 2 = 1 := by
  rw [mul_comm, two_mul_halfCoeff]

@[simp]
theorem halfCoeff_add_halfCoeff : halfCoeff A + halfCoeff A = 1 := by
  have h2 : halfCoeff A + halfCoeff A = 2 * halfCoeff A := by ring
  rw [h2, two_mul_halfCoeff]

/-- The formal series scalar $\frac{1}{2} \in R$. -/
noncomputable def halfSeries : FormalBRSTSeries A n m :=
  ofCoeff (halfCoeff A)

theorem halfSeries_def : (halfSeries : FormalBRSTSeries A n m) = ofCoeff (halfCoeff A) := by rfl

theorem halfSeries_mem_paritySubmodule_zero :
    (halfSeries : FormalBRSTSeries A n m) ∈ paritySubmodule 0 :=
  ofCoeff_mem_paritySubmodule_zero (halfCoeff A)

omit [Algebra ℂ A] in
/-- Coordinate generator $x^i = X^i$ ($i \in \{1, \dots, n\}$) in $R^{n+m, m}$. -/
noncomputable def varCoord (i : Fin n) : FormalBRSTSeries A n m :=
  varX (Fin.castAdd m i)

omit [Algebra ℂ A] in
theorem varCoord_def (i : Fin n) :
    (varCoord i : FormalBRSTSeries A n m) = varX (Fin.castAdd m i) := by rfl

omit [Algebra ℂ A] in
/-- Lagrange-multiplier generator $\lambda_a = X^{n+a}$ ($a \in \{1, \dots, m\}$) in
$R^{n+m, m}$. -/
noncomputable def varLambda (a : Fin m) : FormalBRSTSeries A n m :=
  varX (Fin.natAdd n a)

omit [Algebra ℂ A] in
theorem varLambda_def (a : Fin m) :
    (varLambda a : FormalBRSTSeries A n m) = varX (Fin.natAdd n a) := by rfl

/-- `wickExpectation B P` preserves the degree filtration $F_l$ for every $l \in \mathbb{Z}$. -/
theorem wickExpectation_mem_filtrationSubmodule (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) {l : ℤ} {θ : FormalBRSTSeries A n m}
    (hθ : θ ∈ filtrationSubmodule l) :
    wickExpectation B P θ ∈ filtrationSubmodule l := by
  rw [mem_filtrationSubmodule_iff]
  intro j hj
  rcases j with ⟨γ, β₀⟩
  have hβ₀ : β₀ = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
  subst hβ₀
  have hlaur : laurentCoeff (wickExpectation B P θ) γ ≠ 0 := by
    intro h0
    apply hj
    rw [← algebraMap_ghostZeroToCoeff ((wickExpectation B P θ).coeff (γ, 0)),
      ← laurentCoeff_def, h0, map_zero]
  rw [laurentCoeff_wickExpectation] at hlaur
  obtain ⟨idx, hidx, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlaur
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hidx
  have hdeg := mem_filtrationSubmodule_iff.mp hθ idx hidx.1.1
  rw [bosonDeg_single_h]
  omega

/-- If `θ ∈ filtrationSubmodule (2 * γ + 1)`, the $h^\gamma$-coefficient of
`wickExpectation B P θ` vanishes. -/
theorem laurentCoeff_wickExpectation_eq_zero_of_mem_filtrationSubmodule
    (B : Matrix (Fin (n + m)) (Fin (n + m)) A) (P : Matrix (Fin m) (Fin m) A) {γ : ℤ}
    {θ : FormalBRSTSeries A n m} (hθ : θ ∈ filtrationSubmodule (2 * γ + 1)) :
    laurentCoeff (wickExpectation B P θ) γ = 0 :=
  laurentCoeff_eq_zero_of_mem_filtrationSubmodule
    (wickExpectation_mem_filtrationSubmodule B P hθ)

/-- Monomial vanishing criterion for `wickExpectation B P (L θ) = 0` when `L` shifts the filtration
downward by at most `s`. -/
theorem wickExpectation_eq_zero_of_monomial
    (B : Matrix (Fin (n + m)) (Fin (n + m)) A) (P : Matrix (Fin m) (Fin m) A)
    (L : FormalBRSTSeries A n m →+ FormalBRSTSeries A n m) (s : ℤ)
    (hfilt : ∀ (l : ℤ) {r : FormalBRSTSeries A n m},
      r ∈ filtrationSubmodule l → L r ∈ filtrationSubmodule (l - s))
    (hmonom : ∀ (idx : BosonIndex n m) (u : GhostAlgebra A m),
      wickExpectation B P (L (monomial idx u)) = 0)
    (θ : FormalBRSTSeries A n m) :
    wickExpectation B P (L θ) = 0 := by
  let Φ₁ : FormalBRSTSeries A n m →+ LaurentPowerSeries A :=
    (wickExpectation B P).toAddMonoidHom.comp L
  have h := eq_of_monomial_laurent Φ₁ 0 s
    (fun γ {r} hr ↦ by
      have hLr : L r ∈ filtrationSubmodule (2 * γ + 1) := by
        have h1 := hfilt (2 * γ + s + 1) hr
        exact filtrationSubmodule_antitone (by omega) h1
      exact laurentCoeff_wickExpectation_eq_zero_of_mem_filtrationSubmodule B P hLr)
    (fun γ {_} _ ↦ laurentCoeff_zero γ)
    (fun idx u ↦ hmonom idx u) θ
  exact h

end WickFiltrationAndHelpers

section FaddeevPopovExample

variable {A : Type*} [CommRing A] [Algebra ℂ A] {n m : ℕ}

omit [Algebra ℂ A] in
/-- Formal power series in $A[[X^1, \dots, X^{n+m}]] \subseteq R$: ghost-free series concentrated
at $h^0$. -/
def IsFormalPowerSeriesInX (f : FormalBRSTSeries A n m) : Prop :=
  IsPureBosonic f ∧ ∀ idx : BosonIndex n m, idx.1 ≠ 0 → f.coeff idx = 0

omit [Algebra ℂ A] in
theorem isFormalPowerSeriesInX_iff {f : FormalBRSTSeries A n m} :
    IsFormalPowerSeriesInX f ↔
      IsPureBosonic f ∧ ∀ idx : BosonIndex n m, idx.1 ≠ 0 → f.coeff idx = 0 := Iff.rfl

omit [Algebra ℂ A] in
/-- Formal power series in $A[[x^1, \dots, x^n]] \subseteq R$: elements of
$A[[X^1, \dots, X^{n+m}]]$ independent of the Lagrange multipliers $\lambda_a = X^{n+a}$. -/
def IsFormalPowerSeriesInBaseX (f : FormalBRSTSeries A n m) : Prop :=
  IsFormalPowerSeriesInX f ∧
    ∀ (idx : BosonIndex n m) (a : Fin m), f.coeff idx ≠ 0 → idx.2 (Fin.natAdd n a) = 0

omit [Algebra ℂ A] in
theorem isFormalPowerSeriesInBaseX_iff {f : FormalBRSTSeries A n m} :
    IsFormalPowerSeriesInBaseX f ↔
      IsFormalPowerSeriesInX f ∧
        ∀ (idx : BosonIndex n m) (a : Fin m), f.coeff idx ≠ 0 → idx.2 (Fin.natAdd n a) = 0 :=
  Iff.rfl

omit [Algebra ℂ A] in
/-- Every formal power series in $A[[X^1, \dots, X^{n+m}]]$ lies in $F_0$. -/
theorem isFormalPowerSeriesInX_mem_filtrationSubmodule_zero {f : FormalBRSTSeries A n m}
    (hf : IsFormalPowerSeriesInX f) :
    f ∈ filtrationSubmodule 0 := by
  rw [mem_filtrationSubmodule_iff]
  intro idx hne
  have h1 : idx.1 = 0 := by
    by_contra h10
    exact hne (hf.2 idx h10)
  rw [bosonDeg_eq_two_mul_add_length, h1]
  omega

omit [Algebra ℂ A] in
/-- Scalar constant term $f(0) \in A$ at $h^0 X^0$ of a formal series `f` (extracted via the
empty exterior-basis coordinate). -/
noncomputable def constantCoeffBRST (f : FormalBRSTSeries A n m) : A :=
  ((ghostGenBasis A m).ExteriorAlgebra.repr (f.coeff (0, 0))) ∅

omit [Algebra ℂ A] in
theorem constantCoeffBRST_ofCoeff (c : A) :
    constantCoeffBRST (ofCoeff c : FormalBRSTSeries A n m) = c := by
  have hempty : (ghostGenBasis A m).ExteriorAlgebra ∅ = 1 := by
    rw [(ghostGenBasis A m).exteriorAlgebra_eq_prod_map_sort]
    simp
  rw [constantCoeffBRST, ofCoeff_def, monomial_coeff_self, Algebra.algebraMap_eq_smul_one,
    ← hempty, LinearEquiv.map_smul, Module.Basis.repr_self]
  simp

omit [Algebra ℂ A] in
/-- For $g_0 \in A[[X^1, \dots, X^{n+m}]]$, $g_0 - g_0(0) \in F_1$. -/
theorem sub_constantCoeffBRST_mem_filtrationSubmodule_one {g₀ : FormalBRSTSeries A n m}
    (hg₀ : IsFormalPowerSeriesInX g₀) :
    g₀ - ofCoeff (constantCoeffBRST g₀) ∈ filtrationSubmodule 1 := by
  rw [mem_filtrationSubmodule_iff]
  intro idx hne
  obtain ⟨c, hc⟩ := isPureBosonic_iff.mp hg₀.1 (0, 0)
  have hempty : (ghostGenBasis A m).ExteriorAlgebra ∅ = 1 := by
    rw [(ghostGenBasis A m).exteriorAlgebra_eq_prod_map_sort]
    simp
  have hc_eq : constantCoeffBRST g₀ = c := by
    rw [constantCoeffBRST, ← hc, Algebra.algebraMap_eq_smul_one, ← hempty,
      LinearEquiv.map_smul, Module.Basis.repr_self]
    simp
  by_cases hidx0 : idx = (0, 0)
  · subst hidx0
    exfalso
    apply hne
    rw [sub_coeff, hc_eq, ofCoeff_def, monomial_coeff_self, hc, sub_self]
  · have hof0 : (ofCoeff (constantCoeffBRST g₀) : FormalBRSTSeries A n m).coeff idx = 0 :=
      ofCoeff_coeff_of_ne hidx0 _
    rw [sub_coeff, hof0, sub_zero] at hne
    have h1 : idx.1 = 0 := by
      by_contra h10
      exact hne (hg₀.2 idx h10)
    have h2ne : idx.2 ≠ 0 := fun h20 ↦ hidx0 (Prod.ext h1 h20)
    obtain ⟨k, hk⟩ : ∃ k, idx.2 k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h2ne (Finsupp.ext hall)
    have hlen_pos : 0 < (finsuppList idx.2).length := by
      rw [finsuppList_length]
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨k, Finset.mem_univ k, Nat.pos_of_ne_zero hk⟩
    rw [bosonDeg_eq_two_mul_add_length, h1]
    omega

omit [Algebra ℂ A] in
/-- Faddeev--Popov operator entry $L_a^b := \sum_k D_a^k \partial_k \phi^b$ (Example 3.9). -/
noncomputable def faddeevPopovOp
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m)
    (φ : Fin m → FormalBRSTSeries A n m) (a b : Fin m) : FormalBRSTSeries A n m :=
  ∑ k : Fin (n + m), D a k * partialX k (φ b)

omit [Algebra ℂ A] in
theorem faddeevPopovOp_def
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m)
    (φ : Fin m → FormalBRSTSeries A n m) (a b : Fin m) :
    faddeevPopovOp D φ a b = ∑ k : Fin (n + m), D a k * partialX k (φ b) := by rfl

/-- Scaled Faddeev--Popov action
$$\frac{i}{h} S := \frac{i}{h}\left(f + \sum_{a=1}^m \lambda_a \phi^a\right)
  + \sum_{a, b = 1}^m c^a \bar{c}_b L_a^b$$
from Example 3.9 (`exampleoffp1`). -/
noncomputable def iOverHFaddeevPopovAction
    (f : FormalBRSTSeries A n m) (φ : Fin m → FormalBRSTSeries A n m)
    (L : Fin m → Fin m → FormalBRSTSeries A n m) : FormalBRSTSeries A n m :=
  iOverH * (f + ∑ a : Fin m, varLambda a * φ a) +
    ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * L a b

theorem iOverHFaddeevPopovAction_def
    (f : FormalBRSTSeries A n m) (φ : Fin m → FormalBRSTSeries A n m)
    (L : Fin m → Fin m → FormalBRSTSeries A n m) :
    iOverHFaddeevPopovAction f φ L =
      iOverH * (f + ∑ a : Fin m, varLambda a * φ a) +
        ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * L a b := by rfl

/-- Interaction part of the scaled Faddeev--Popov action
$$\frac{i}{h} S_{\mathrm{int}} := \frac{i}{h}\left(f + \sum_a \lambda_a \phi^a - A_0
  - \frac{1}{2} \sum_{i, j} B_{ij} X^i X^j\right) + \sum_{a, b} c^a \bar{c}_b (L_a^b - P_a^b)$$
from Example 3.9 (`exampleoffp1`). -/
noncomputable def iOverHFaddeevPopovIntAction
    (f : FormalBRSTSeries A n m) (φ : Fin m → FormalBRSTSeries A n m)
    (L : Fin m → Fin m → FormalBRSTSeries A n m) (A₀ : A)
    (B : Matrix (Fin (n + m)) (Fin (n + m)) A) (P : Matrix (Fin m) (Fin m) A) :
    FormalBRSTSeries A n m :=
  iOverH * (f + (∑ a : Fin m, varLambda a * φ a) - ofCoeff A₀ -
      halfSeries * ∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) +
    ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * (L a b - ofCoeff (P a b))

theorem iOverHFaddeevPopovIntAction_def
    (f : FormalBRSTSeries A n m) (φ : Fin m → FormalBRSTSeries A n m)
    (L : Fin m → Fin m → FormalBRSTSeries A n m) (A₀ : A)
    (B : Matrix (Fin (n + m)) (Fin (n + m)) A) (P : Matrix (Fin m) (Fin m) A) :
    iOverHFaddeevPopovIntAction f φ L A₀ B P =
      iOverH * (f + (∑ a : Fin m, varLambda a * φ a) - ofCoeff A₀ -
          halfSeries * ∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) +
        ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * (L a b - ofCoeff (P a b)) := by rfl

/-- Decomposition $\frac{i}{h} S = \frac{i}{h} A_0 + \frac{i}{2h} B_{ij} X^i X^j
+ c^a \bar{c}_b P_a^b + \frac{i}{h} S_{\mathrm{int}}$. -/
theorem iOverHFaddeevPopovIntAction_eq_sub
    (f : FormalBRSTSeries A n m) (φ : Fin m → FormalBRSTSeries A n m)
    (L : Fin m → Fin m → FormalBRSTSeries A n m) (A₀ : A)
    (B : Matrix (Fin (n + m)) (Fin (n + m)) A) (P : Matrix (Fin m) (Fin m) A) :
    iOverHFaddeevPopovIntAction f φ L A₀ B P =
      iOverHFaddeevPopovAction f φ L -
        (iOverH * ofCoeff A₀ +
          iOverH * (halfSeries *
            ∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) +
          ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * ofCoeff (P a b)) := by
  unfold iOverHFaddeevPopovIntAction iOverHFaddeevPopovAction
  have hghost : (∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * (L a b - ofCoeff (P a b))) =
      (∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * L a b) -
        ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * ofCoeff (P a b) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hghost]
  simp only [mul_sub]
  abel

/-- **Example 3.9 degree check**: When the quadratic expansion
$f + \sum_a \lambda_a \phi^a - A_0 - \frac{1}{2} B_{ij} X^i X^j \in F_3$ and the linear ghost
expansion $L_a^b - P_a^b \in F_1$ hold, the interaction action satisfies
$\frac{i}{h} S_{\mathrm{int}} \in F_1$. -/
theorem iOverHFaddeevPopovIntAction_mem_filtrationSubmodule_one
    {f : FormalBRSTSeries A n m} {φ : Fin m → FormalBRSTSeries A n m}
    {L : Fin m → Fin m → FormalBRSTSeries A n m} {A₀ : A}
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} {P : Matrix (Fin m) (Fin m) A}
    (hBoson : f + (∑ a : Fin m, varLambda a * φ a) - ofCoeff A₀ -
        halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) ∈
      filtrationSubmodule 3)
    (hGhost : ∀ a b : Fin m, L a b - ofCoeff (P a b) ∈ filtrationSubmodule 1) :
    iOverHFaddeevPopovIntAction f φ L A₀ B P ∈ filtrationSubmodule 1 := by
  unfold iOverHFaddeevPopovIntAction
  refine (filtrationSubmodule 1).add_mem ?_ ?_
  · have hiOverH : (iOverH : FormalBRSTSeries A n m) ∈ filtrationSubmodule (-2) := by
      rw [mem_filtrationSubmodule_iff]
      intro idx hne
      rw [iOverH_def, iSeries_def, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def, smul_coeff,
        varHInv_def] at hne
      have hidx : idx = (-1, 0) := by
        by_contra hne_idx
        exact hne (by simp [monomial_coeff_of_ne hne_idx])
      subst hidx
      simp [bosonDeg_single_h]
    have hmul := mul_mem_filtrationSubmodule hiOverH hBoson
    simpa using hmul
  · refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
    have hcc : (varC a * varCBar b : FormalBRSTSeries A n m) ∈ filtrationSubmodule 0 := by
      rw [varC_def, varCBar_def, ofGhost_mul, ofGhost_def, mem_filtrationSubmodule_iff]
      intro idx hne
      have hidx : idx = (0, 0) := by
        by_contra hne0
        exact hne (monomial_coeff_of_ne hne0 _)
      subst hidx
      simp
    simpa using mul_mem_filtrationSubmodule hcc (hGhost a b)

/-- When $L_a^b \in R_0$ and $f, \phi^a \in R_0$ are even, $\frac{i}{h} S_{\mathrm{int}} \in R_0$ is
even. -/
theorem iOverHFaddeevPopovIntAction_mem_paritySubmodule_zero
    {f : FormalBRSTSeries A n m} {φ : Fin m → FormalBRSTSeries A n m}
    {L : Fin m → Fin m → FormalBRSTSeries A n m} (A₀ : A)
    (B : Matrix (Fin (n + m)) (Fin (n + m)) A) (P : Matrix (Fin m) (Fin m) A)
    (hf : f ∈ paritySubmodule 0) (hφ : ∀ a, φ a ∈ paritySubmodule 0)
    (hL : ∀ a b, L a b ∈ paritySubmodule 0) :
    iOverHFaddeevPopovIntAction f φ L A₀ B P ∈ paritySubmodule 0 := by
  unfold iOverHFaddeevPopovIntAction
  refine (paritySubmodule 0).add_mem ?_ ?_
  · have hlam : (∑ a : Fin m, varLambda a * φ a) ∈ paritySubmodule 0 :=
      Submodule.sum_mem _ fun a _ ↦ by
        rw [varLambda_def]
        simpa using mul_mem_paritySubmodule (varX_mem_paritySubmodule_zero _) (hφ a)
    have hquad : (halfSeries * ∑ i : Fin (n + m), ∑ j : Fin (n + m),
        ofCoeff (B i j) * varX i * varX j) ∈ paritySubmodule 0 := by
      have hsum : (∑ i : Fin (n + m), ∑ j : Fin (n + m),
          ofCoeff (B i j) * varX i * varX j) ∈ paritySubmodule 0 :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ by
          have h1 : ofCoeff (B i j) * varX i ∈ paritySubmodule (A := A) (n := n) (m := m) 0 := by
            simpa using mul_mem_paritySubmodule
              (ofCoeff_mem_paritySubmodule_zero (B i j)) (varX_mem_paritySubmodule_zero i)
          simpa using mul_mem_paritySubmodule h1 (varX_mem_paritySubmodule_zero j)
      simpa using mul_mem_paritySubmodule halfSeries_mem_paritySubmodule_zero hsum
    have hinner : f + (∑ a : Fin m, varLambda a * φ a) - ofCoeff A₀ -
        halfSeries * (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) ∈
        paritySubmodule 0 :=
      (paritySubmodule 0).sub_mem
        ((paritySubmodule 0).sub_mem ((paritySubmodule 0).add_mem hf hlam)
          (ofCoeff_mem_paritySubmodule_zero A₀))
        hquad
    simpa using mul_mem_paritySubmodule iOverH_mem_paritySubmodule_zero hinner
  · refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
    have hcc : (varC a * varCBar b : FormalBRSTSeries A n m) ∈ paritySubmodule 0 := by
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [← h11]
      exact mul_mem_paritySubmodule
        (varC_mem_paritySubmodule_one a) (varCBar_mem_paritySubmodule_one b)
    have hLP : L a b - ofCoeff (P a b) ∈ paritySubmodule 0 :=
      (paritySubmodule 0).sub_mem (hL a b) (ofCoeff_mem_paritySubmodule_zero (P a b))
    simpa using mul_mem_paritySubmodule hcc hLP

/-- **Example 3.9 & Theorem 5.11 leading-order evaluation**: For $\alpha \in F_1$ and
$g_0 \in A[[X^1, \dots, X^{n+m}]]$, $\langle \exp(\alpha) g_0 \rangle_{B, P} \in F_0$ has
$h^0$-coefficient equal to $g_0(0)$. -/
theorem laurentCoeff_wickExpectation_expSeries_mul_zero [Algebra ℚ A]
    (B : Matrix (Fin (n + m)) (Fin (n + m)) A) (P : Matrix (Fin m) (Fin m) A)
    {α g₀ : FormalBRSTSeries A n m} (hα : α ∈ filtrationSubmodule 1)
    (hg₀ : IsFormalPowerSeriesInX g₀) :
    laurentCoeff (wickExpectation B P (expSeries α * g₀)) 0 = constantCoeffBRST g₀ := by
  let c₀ := constantCoeffBRST g₀
  have hsplit : expSeries α * g₀ =
      ofCoeff c₀ + ((expSeries α - 1) * g₀ + (g₀ - ofCoeff c₀)) := by
    simp only [sub_mul, one_mul]
    abel
  have hrem : (expSeries α - 1) * g₀ + (g₀ - ofCoeff c₀) ∈ filtrationSubmodule 1 := by
    refine (filtrationSubmodule 1).add_mem ?_
      (sub_constantCoeffBRST_mem_filtrationSubmodule_one hg₀)
    have hprod := mul_mem_filtrationSubmodule
      (expSeries_sub_one_mem_filtrationSubmodule_one hα)
      (isFormalPowerSeriesInX_mem_filtrationSubmodule_zero hg₀)
    simpa using hprod
  have h0 : laurentCoeff (wickExpectation B P ((expSeries α - 1) * g₀ + (g₀ - ofCoeff c₀))) 0 = 0 :=
    laurentCoeff_wickExpectation_eq_zero_of_mem_filtrationSubmodule B P (by simpa using hrem)
  rw [hsplit, LinearMap.map_add, laurentCoeff_add, h0, add_zero, wickExpectation_ofCoeff,
    laurentCoeff_ofCoeff]
  simp [c₀]

/-- **Example 3.9 & Theorem 5.11 invertibility**: For $\alpha \in F_1$ and
$g_0 \in A[[X^1, \dots, X^{n+m}]]$ with `IsUnit (constantCoeffBRST g₀)`, the formal series
$\langle \exp(\alpha) g_0 \rangle_{B, P} = g_0(0) + O(h)$ is a unit in `LaurentPowerSeries A`. -/
theorem isUnit_wickExpectation_expSeries_mul [Algebra ℚ A]
    (B : Matrix (Fin (n + m)) (Fin (n + m)) A) (P : Matrix (Fin m) (Fin m) A)
    {α g₀ : FormalBRSTSeries A n m} (hα : α ∈ filtrationSubmodule 1)
    (hg₀ : IsFormalPowerSeriesInX g₀) (hu : IsUnit (constantCoeffBRST g₀)) :
    IsUnit (wickExpectation B P (expSeries α * g₀)) := by
  refine isUnit_laurent_of_mem_filtrationSubmodule_zero ?_ ?_
  · refine wickExpectation_mem_filtrationSubmodule B P ?_
    simpa using mul_mem_filtrationSubmodule
      (expSeries_mem_filtrationSubmodule_zero hα)
      (isFormalPowerSeriesInX_mem_filtrationSubmodule_zero hg₀)
  · rwa [laurentCoeff_wickExpectation_expSeries_mul_zero B P hα hg₀]

end FaddeevPopovExample

section SymmetriesAndIntegrationByParts

variable {A : Type*} [CommRing A] [Algebra ℂ A] {n m : ℕ}

omit [Algebra ℂ A] in
/-- Structure constants $f_{ab}^c$ (`fStruct a b c` $= f_{ab}^c$) of an $m$-dimensional unimodular
Lie algebra $\mathfrak{g}$ over $A$: skew-symmetry, the Jacobi identity, and unimodularity
$\sum_a f_{ab}^a = 0$. -/
def IsUnimodularLieStructure (fStruct : Fin m → Fin m → Fin m → A) : Prop :=
  (∀ a b c : Fin m, fStruct a b c = -fStruct b a c) ∧
  (∀ a b c d : Fin m,
    ∑ e : Fin m,
      (fStruct a b e * fStruct e c d +
       fStruct b c e * fStruct e a d +
       fStruct c a e * fStruct e b d) = 0) ∧
  (∀ b : Fin m, ∑ a : Fin m, fStruct a b a = 0)

omit [Algebra ℂ A] in
theorem isUnimodularLieStructure_iff {fStruct : Fin m → Fin m → Fin m → A} :
    IsUnimodularLieStructure fStruct ↔
      (∀ a b c : Fin m, fStruct a b c = -fStruct b a c) ∧
      (∀ a b c d : Fin m,
        ∑ e : Fin m,
          (fStruct a b e * fStruct e c d +
           fStruct b c e * fStruct e a d +
           fStruct c a e * fStruct e b d) = 0) ∧
      (∀ b : Fin m, ∑ a : Fin m, fStruct a b a = 0) := Iff.rfl

omit [Algebra ℂ A] in
theorem unimodular_trace_right {fStruct : Fin m → Fin m → Fin m → A}
    (hLie : IsUnimodularLieStructure fStruct) (b : Fin m) :
    (∑ a : Fin m, fStruct b a a) = 0 := by
  have hskew : (∑ a : Fin m, fStruct b a a) = -(∑ a : Fin m, fStruct a b a) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ hLie.1 b a a
  rw [hskew, hLie.2.2 b, neg_zero]

omit [Algebra ℂ A] in
/-- Formal Lie algebra action $[D_a, D_b] = f_{ab}^c D_c$ of formal vector fields
$D_a = D_a^k \partial_k$ on $R$:
$$\sum_k \left(D_a^k \partial_k D_b^l - D_b^k \partial_k D_a^l\right)
  = \sum_c f_{ab}^c D_c^l.$$ -/
def IsFormalLieAction (fStruct : Fin m → Fin m → Fin m → A)
    (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m) : Prop :=
  ∀ (a b : Fin m) (l : Fin (n + m)),
    (∑ k : Fin (n + m), (D a k * partialX k (D b l) - D b k * partialX k (D a l))) =
      ∑ c : Fin m, fStruct a b c • D c l

omit [Algebra ℂ A] in
theorem isFormalLieAction_iff {fStruct : Fin m → Fin m → Fin m → A}
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m} :
    IsFormalLieAction fStruct D ↔
      ∀ (a b : Fin m) (l : Fin (n + m)),
        (∑ k : Fin (n + m), (D a k * partialX k (D b l) - D b k * partialX k (D a l))) =
          ∑ c : Fin m, fStruct a b c • D c l := Iff.rfl

omit [Algebra ℂ A] in
/-- **Definition 4.1 (invariant function)**: $f \in A[[X^1, \dots, X^{n+m}]]$ is
$\mathfrak{g}$-invariant if $\sum_k D_a^k \partial_k f = 0$ for every $a \in \{1, \dots, m\}$. -/
def IsInvariantSeries (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m)
    (f : FormalBRSTSeries A n m) : Prop :=
  IsFormalPowerSeriesInX f ∧ ∀ a : Fin m, ∑ k : Fin (n + m), D a k * partialX k f = 0

omit [Algebra ℂ A] in
theorem isInvariantSeries_iff {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    {f : FormalBRSTSeries A n m} :
    IsInvariantSeries D f ↔
      IsFormalPowerSeriesInX f ∧ ∀ a : Fin m, ∑ k : Fin (n + m), D a k * partialX k f = 0 :=
  Iff.rfl

omit [Algebra ℂ A] in
/-- **Definition 4.1 (invariant density)**: $\rho \, dX^1 \cdots dX^{n+m}$ is
$\mathfrak{g}$-invariant if $\rho \in A[[X^1, \dots, X^{n+m}]]$ and
$\sum_k (D_a^k \partial_k \rho + (\partial_k D_a^k)\rho) = 0$ for every $a \in \{1, \dots, m\}$. -/
def IsInvariantDensity (D : Fin m → Fin (n + m) → FormalBRSTSeries A n m)
    (ρ : FormalBRSTSeries A n m) : Prop :=
  IsFormalPowerSeriesInX ρ ∧
    ∀ a : Fin m, ∑ k : Fin (n + m), (D a k * partialX k ρ + partialX k (D a k) * ρ) = 0

omit [Algebra ℂ A] in
theorem isInvariantDensity_iff {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    {ρ : FormalBRSTSeries A n m} :
    IsInvariantDensity D ρ ↔
      IsFormalPowerSeriesInX ρ ∧
        ∀ a : Fin m, ∑ k : Fin (n + m), (D a k * partialX k ρ + partialX k (D a k) * ρ) = 0 :=
  Iff.rfl

omit [Algebra ℂ A] in
/-- Equivalent divergence form $\sum_k \partial_k(D_a^k \rho) = 0$ of `IsInvariantDensity`. -/
theorem sum_partialX_mul_eq_zero_of_isInvariantDensity
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m} {ρ : FormalBRSTSeries A n m}
    (hρ : IsInvariantDensity D ρ) (a : Fin m) :
    (∑ k : Fin (n + m), partialX k (D a k * ρ)) = 0 := by
  have hcongr : (∑ k : Fin (n + m), partialX k (D a k * ρ)) =
      ∑ k : Fin (n + m), (D a k * partialX k ρ + partialX k (D a k) * ρ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partialX_mul, add_comm]
  rw [hcongr, hρ.2 a]

omit [Algebra ℂ A] in
/-- Product rule for `partialX j` on an ordered coordinate product $X^{s_0} \cdots X^{s_M}$. -/
theorem partialX_prod_varX (j : Fin (n + m)) :
    ∀ {M : ℕ} (s : Fin (M + 1) → Fin (n + m)),
      partialX j ((List.ofFn fun i : Fin (M + 1) ↦ (varX (s i) : FormalBRSTSeries A n m)).prod) =
        ∑ l : Fin (M + 1),
          if s l = j then
            (List.ofFn fun x : Fin M ↦ (varX (s (l.succAbove x)) : FormalBRSTSeries A n m)).prod
          else 0
  | 0, s => by
    rw [Fin.sum_univ_one]
    simp [partialX_varX]
  | M + 1, s => by
    rw [List.ofFn_succ, List.prod_cons, partialX_mul, partialX_varX]
    have ih := partialX_prod_varX j (s ∘ Fin.succ)
    dsimp only [Function.comp_def] at ih
    rw [ih, Finset.mul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with h
      · rw [List.ofFn_succ, List.prod_cons]
        simp only [Fin.succ_succAbove_succ]
        have h0 : l.succ.succAbove 0 = 0 := by ext; simp [Fin.succAbove]
        rw [h0]
      · simp

omit [Algebra ℂ A] in
private theorem partialX_monomial_h (j : Fin (n + m)) (α : ℤ) (f : FormalBRSTSeries A n m) :
    partialX j (monomial (α, 0) 1 * f) = monomial (α, 0) 1 * partialX j f := by
  have hm0 : partialX j (monomial (α, 0) 1 : FormalBRSTSeries A n m) = 0 := by
    ext idx
    have hne : (idx.1, idx.2 + Finsupp.single j 1) ≠ (α, 0) := by
      intro heq
      have h2 := congrArg (fun p : BosonIndex n m ↦ p.2 j) heq
      simp at h2
    simp [monomial_coeff_of_ne hne]
  rw [partialX_mul, hm0, zero_mul, zero_add]

private theorem wickExpectation_monomial_h_mul (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (α : ℤ) (f : FormalBRSTSeries A n m) :
    wickExpectation B P (monomial (α, 0) 1 * f) =
      laurentMonomial α 1 * wickExpectation B P f := by
  induction α using Int.induction_on with
  | zero =>
    have h0 : (monomial (0, 0) 1 : FormalBRSTSeries A n m) = 1 := rfl
    have hl0 : (laurentMonomial 0 (1 : A) : LaurentPowerSeries A) = 1 := by
      rw [laurentMonomial_zero_eq_ofCoeff, ← one_eq_ofCoeff_one]
    rw [h0, hl0, one_mul, one_mul]
  | succ k ih =>
    have hstep1 : (monomial ((k : ℤ) + 1, 0) 1 : FormalBRSTSeries A n m) =
        varH * monomial (k, 0) 1 := by
      rw [varH_def, monomial_mul_monomial, mul_one]
      congr 1
      ext <;> [ (dsimp; omega); simp ]
    have hstep2 : (laurentMonomial ((k : ℤ) + 1) (1 : A) : LaurentPowerSeries A) =
        varH * laurentMonomial k 1 := by
      have hv : (varH : LaurentPowerSeries A) = laurentMonomial 1 (1 : A) := by
        rw [varH_def, laurentMonomial_def, map_one]
      rw [hv, laurentMonomial_mul, mul_one]
      congr 1
      omega
    rw [hstep1, mul_assoc, wickExpectation_varH_mul, ih, hstep2, mul_assoc]
  | pred k ih =>
    have hstep1 : (monomial (-(k : ℤ) - 1, 0) 1 : FormalBRSTSeries A n m) =
        varHInv * monomial (-(k : ℤ), 0) 1 := by
      rw [varHInv_def, monomial_mul_monomial, mul_one]
      congr 1
      ext <;> [ (dsimp; omega); simp ]
    have hstep2 : (laurentMonomial (-(k : ℤ) - 1) (1 : A) : LaurentPowerSeries A) =
        varHInv * laurentMonomial (-(k : ℤ)) 1 := by
      have hv : (varHInv : LaurentPowerSeries A) = laurentMonomial (-1) (1 : A) := by
        rw [varHInv_def, laurentMonomial_def, map_one]
      rw [hv, laurentMonomial_mul, mul_one]
      congr 1
      omega
    rw [hstep1, mul_assoc, wickExpectation_varHInv_mul, ih, hstep2, mul_assoc]

private theorem wickExpectation_partialX_ibp_prod_varX
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    (P : Matrix (Fin m) (Fin m) A) (j : Fin (n + m)) {N : ℕ} (s : Fin N → Fin (n + m)) :
    wickExpectation B P
      (-(invIH : FormalBRSTSeries A n m) *
        (∑ i : Fin (n + m), ofCoeff (B i j) * varX i *
          (List.ofFn fun l : Fin N ↦ (varX (s l) : FormalBRSTSeries A n m)).prod) +
        partialX j ((List.ofFn fun l : Fin N ↦
          (varX (s l) : FormalBRSTSeries A n m)).prod)) = 0 := by
  cases N with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil]
    have hp0 : partialX j (1 : FormalBRSTSeries A n m) = 0 := by
      rw [one_eq_ofCoeff_one]
      exact partialX_ofCoeff j 1
    rw [hp0, add_zero, neg_mul, map_neg, wickExpectation_invIH_mul, map_sum]
    have hsum0 : (∑ i : Fin (n + m),
        wickExpectation B P (ofCoeff (B i j) * varX i * 1)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [mul_one, wickExpectation_ofCoeff_mul, wickExpectation_varX, mul_zero]
    rw [hsum0, mul_zero, neg_zero]
  | succ M =>
    let g := (List.ofFn fun l : Fin (M + 1) ↦ (varX (s l) : FormalBRSTSeries A n m)).prod
    rw [map_add, neg_mul, map_neg, wickExpectation_invIH_mul, map_sum, partialX_prod_varX j s,
      map_sum]
    by_cases hEv : Even (M + 2)
    · have hfirst : ∀ i : Fin (n + m),
          wickExpectation B P (ofCoeff (B i j) * varX i * g) =
            ofCoeff (B j i) * ihSeries *
              ∑ l : Fin (M + 1),
                ofCoeff ((B⁻¹) i (s l)) *
                  wickExpectation B P
                    ((List.ofFn fun x : Fin M ↦
                      (varX (s (l.succAbove x)) : FormalBRSTSeries A n m)).prod) := by
        intro i
        let consIS : Fin (M + 2) → Fin (n + m) := Fin.cons (α := fun _ ↦ Fin (n + m)) i s
        have hcons : varX i * g =
            (List.ofFn fun k : Fin (M + 2) ↦
              (varX (consIS k) : FormalBRSTSeries A n m)).prod := by
          rw [List.ofFn_succ, List.prod_cons]
          rfl
        rw [mul_assoc, wickExpectation_ofCoeff_mul, hcons,
          wickExpectation_prod_varX_even hB P hEv consIS]
        have hij : B i j = B j i := (hB.apply i j).symm
        rw [hij, ← mul_assoc]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hc0 : consIS 0 = i := rfl
        have hcl : consIS l.succ = s l := rfl
        have hco : (fun x : Fin M ↦ (varX (consIS (omitZeroAndSucc l x)) :
            FormalBRSTSeries A n m)) =
            fun x : Fin M ↦ varX (s (l.succAbove x)) := by
          ext x
          rw [omitZeroAndSucc_apply]
          rfl
        rw [hc0, hcl, hco]
      rw [Finset.sum_congr rfl fun i _ ↦ hfirst i]
      have hpull : -(invIH : LaurentPowerSeries A) *
          (∑ i : Fin (n + m),
            ofCoeff (B j i) * ihSeries *
              ∑ l : Fin (M + 1),
                ofCoeff ((B⁻¹) i (s l)) *
                  wickExpectation B P
                    ((List.ofFn fun x : Fin M ↦
                      (varX (s (l.succAbove x)) : FormalBRSTSeries A n m)).prod)) =
          -∑ l : Fin (M + 1),
            (∑ i : Fin (n + m), ofCoeff (B j i * (B⁻¹) i (s l))) *
              wickExpectation B P
                ((List.ofFn fun x : Fin M ↦
                  (varX (s (l.succAbove x)) : FormalBRSTSeries A n m)).prod) := by
        rw [neg_mul, Finset.mul_sum]
        congr 1
        trans ∑ i : Fin (n + m), ∑ l : Fin (M + 1),
            ofCoeff (B j i * (B⁻¹) i (s l)) *
              wickExpectation B P
                ((List.ofFn fun x : Fin M ↦
                  (varX (s (l.succAbove x)) : FormalBRSTSeries A n m)).prod)
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have h1 : (invIH : LaurentPowerSeries A) *
              (ofCoeff (B j i) * ihSeries *
                (ofCoeff ((B⁻¹) i (s l)) *
                  wickExpectation B P
                    ((List.ofFn fun x : Fin M ↦
                      (varX (s (l.succAbove x)) : FormalBRSTSeries A n m)).prod))) =
              (invIH * ihSeries) * (ofCoeff (B j i) * ofCoeff ((B⁻¹) i (s l))) *
                wickExpectation B P
                  ((List.ofFn fun x : Fin M ↦
                    (varX (s (l.succAbove x)) : FormalBRSTSeries A n m)).prod) := by ring
          rw [h1, invIH_mul_ihSeries, one_mul, ← algebraMap_eq_ofCoeff,
            ← algebraMap_eq_ofCoeff, ← map_mul, algebraMap_eq_ofCoeff]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
      rw [← neg_mul, hpull]
      have hmat : ∀ l : Fin (M + 1),
          (∑ i : Fin (n + m), (ofCoeff (B j i * (B⁻¹) i (s l)) : LaurentPowerSeries A)) =
            if s l = j then 1 else 0 := by
        intro l
        have hsum_coeff : (∑ i : Fin (n + m),
            (ofCoeff (B j i * (B⁻¹) i (s l)) : LaurentPowerSeries A)) =
            ofCoeff (∑ i : Fin (n + m), B j i * (B⁻¹) i (s l)) := by
          simp only [← algebraMap_eq_ofCoeff, map_sum]
        rw [hsum_coeff]
        have hmul_inv : (∑ i : Fin (n + m), B j i * (B⁻¹) i (s l)) =
            (B * B⁻¹) j (s l) := Matrix.mul_apply.symm
        rw [hmul_inv, Matrix.mul_nonsing_inv B hBdet, Matrix.one_apply]
        by_cases hlj : s l = j
        · subst hlj; simp [← one_eq_ofCoeff_one]
        · have hne : j ≠ s l := Ne.symm hlj
          simp only [hlj, hne, ↓reduceIte, ← algebraMap_eq_ofCoeff, map_zero]
      have match_terms :
          (∑ l : Fin (M + 1),
            (∑ i : Fin (n + m), ofCoeff (B j i * (B⁻¹) i (s l))) *
              wickExpectation B P
                ((List.ofFn fun x : Fin M ↦
                  (varX (s (l.succAbove x)) : FormalBRSTSeries A n m)).prod)) =
          ∑ l : Fin (M + 1),
            wickExpectation B P
              (if s l = j then
                (List.ofFn fun x : Fin M ↦
                  (varX (s (l.succAbove x)) : FormalBRSTSeries A n m)).prod
              else 0) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hmat l]
        split_ifs <;> simp
      rw [match_terms, neg_add_cancel]
    · have hNotM : ¬Even M := fun ⟨q, hq⟩ ↦ hEv ⟨q + 1, by omega⟩
      have h1 : (∑ i : Fin (n + m), wickExpectation B P (ofCoeff (B i j) * varX i * g)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        let consIS : Fin (M + 2) → Fin (n + m) := Fin.cons (α := fun _ ↦ Fin (n + m)) i s
        have hcons : varX i * g =
            (List.ofFn fun k : Fin (M + 2) ↦
              (varX (consIS k) : FormalBRSTSeries A n m)).prod := by
          rw [List.ofFn_succ, List.prod_cons]
          rfl
        rw [mul_assoc, wickExpectation_ofCoeff_mul, hcons,
          wickExpectation_prod_varX hB P consIS]
        simp [hEv]
      have h2 : (∑ l : Fin (M + 1),
          wickExpectation B P
            (if s l = j then
              (List.ofFn fun x : Fin M ↦
                (varX (s (l.succAbove x)) : FormalBRSTSeries A n m)).prod
            else 0)) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        split_ifs with hlj
        · have hsub : (List.ofFn fun x : Fin M ↦
              (varX (s (l.succAbove x)) : FormalBRSTSeries A n m)).prod =
              (List.ofFn fun x : Fin M ↦
                (varX ((s ∘ l.succAbove) x) : FormalBRSTSeries A n m)).prod := rfl
          rw [hsub, wickExpectation_prod_varX hB P (s ∘ l.succAbove)]
          simp [hNotM]
        · simp
      rw [h1, h2, mul_zero, neg_zero, add_zero]

/-- **Proposition 4.5** (`identityofpartialk`): For symmetric invertible $B$ and any $\theta \in R$,
$$\left\langle -\frac{1}{ih} \sum_{i=1}^{n+m} B_{ij} X^i \theta
  + \partial_j \theta \right\rangle_{B, P} = 0.$$ -/
theorem wickExpectation_partialX_ibp
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    (P : Matrix (Fin m) (Fin m) A) (j : Fin (n + m)) (θ : FormalBRSTSeries A n m) :
    wickExpectation B P
      (-(invIH : FormalBRSTSeries A n m) *
        (∑ i : Fin (n + m), ofCoeff (B i j) * varX i * θ) + partialX j θ) = 0 := by
  let qX : FormalBRSTSeries A n m :=
    -(invIH : FormalBRSTSeries A n m) * ∑ i : Fin (n + m), ofCoeff (B i j) * varX i
  have hrewrite : ∀ r : FormalBRSTSeries A n m,
      -(invIH : FormalBRSTSeries A n m) *
        (∑ i : Fin (n + m), ofCoeff (B i j) * varX i * r) + partialX j r =
      qX * r + partialX j r := by
    intro r
    dsimp only [qX]
    rw [mul_assoc, Finset.sum_mul]
  rw [hrewrite θ]
  let L : FormalBRSTSeries A n m →+ FormalBRSTSeries A n m :=
    { toFun := fun r ↦ qX * r + partialX j r
      map_zero' := by simp
      map_add' := fun r₁ r₂ ↦ by
        rw [mul_add, map_add]
        abel }
  have hqX_mem : qX ∈ filtrationSubmodule (-1) := by
    dsimp only [qX]
    rw [neg_invIH]
    have hiOverH : (iOverH : FormalBRSTSeries A n m) ∈ filtrationSubmodule (-2) := by
      rw [mem_filtrationSubmodule_iff]
      intro idx hne
      rw [iOverH_def, iSeries_def, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def, smul_coeff,
        varHInv_def] at hne
      have hidx : idx = (-1, 0) := by
        by_contra hne_idx
        exact hne (by simp [monomial_coeff_of_ne hne_idx])
      subst hidx
      simp [bosonDeg_single_h]
    have hsum : (∑ i : Fin (n + m), ofCoeff (B i j) * varX i) ∈ filtrationSubmodule 1 := by
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hof : (ofCoeff (B i j) : FormalBRSTSeries A n m) ∈ filtrationSubmodule 0 := by
        rw [mem_filtrationSubmodule_iff]
        intro idx hne
        have hidx : idx = (0, 0) := by
          by_contra hne0
          exact hne (ofCoeff_coeff_of_ne hne0 _)
        subst hidx
        simp
      have hvx : (varX i : FormalBRSTSeries A n m) ∈ filtrationSubmodule 1 := by
        rw [varX_def, mem_filtrationSubmodule_iff]
        intro idx hne
        have hidx : idx = (0, Finsupp.single i 1) := by
          by_contra hne0
          exact hne (monomial_coeff_of_ne hne0 _)
        subst hidx
        simp [bosonDeg_def]
      simpa using mul_mem_filtrationSubmodule hof hvx
    simpa using mul_mem_filtrationSubmodule hiOverH hsum
  refine wickExpectation_eq_zero_of_monomial B P L 1
    (fun l {r} hr ↦ ?_) (fun idx u ↦ ?_) θ
  · dsimp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    refine (filtrationSubmodule (l - 1)).add_mem ?_ (partialX_mem_filtrationSubmodule j hr)
    have hm := mul_mem_filtrationSubmodule hqX_mem hr
    exact filtrationSubmodule_antitone (by omega) hm
  · dsimp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rcases idx with ⟨α, β⟩
    let s := finsuppCoords β
    let Pβ := (List.ofFn fun l : Fin (finsuppList β).length ↦
      (varX (s l) : FormalBRSTSeries A n m)).prod
    have hPβ_eq : Pβ = monomial (0, β) 1 := by
      dsimp only [Pβ]
      rw [prod_varX_eq_monomial s, coordsToFinsupp_finsuppCoords]
    have hmon_decomp : (monomial (α, β) u : FormalBRSTSeries A n m) =
        (monomial (α, 0) 1 * Pβ) * ofGhost u := by
      rw [hPβ_eq, ofGhost_def, monomial_mul_monomial, monomial_mul_monomial, mul_one, one_mul]
      congr 1
      ext <;> simp
    have hqX_comm_h : Commute qX (monomial (α, 0) 1) := by
      refine (commute_of_mem_paritySubmodule_zero ?_ qX).symm
      exact monomial_mem_paritySubmodule (α, 0) one_mem_ghostParity_zero
    have hPβ_bos : IsPureBosonic Pβ := by
      rw [hPβ_eq, isPureBosonic_iff]
      intro idx'
      by_cases h : idx' = (0, β)
      · subst h; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [monomial_coeff_of_ne h]⟩
    have hqXP_bos : IsPureBosonic (qX * Pβ + partialX j Pβ) := by
      have hqX_bos : IsPureBosonic qX := by
        dsimp only [qX]
        rw [neg_invIH, iOverH_def, iSeries_def]
        have hi : IsPureBosonic (ofCoeff (iCoeff A) * varHInv : FormalBRSTSeries A n m) :=
          isPureBosonic_mul (isPureBosonic_ofCoeff _) isPureBosonic_varHInv
        have hsum_bos : ∀ S : Finset (Fin (n + m)),
            IsPureBosonic (∑ i ∈ S, (ofCoeff (B i j) * varX i : FormalBRSTSeries A n m)) := by
          intro S
          classical
          induction S using Finset.induction_on with
          | empty =>
            have hz0 : (0 : FormalBRSTSeries A n m) = ofCoeff (0 : A) := by
              rw [← algebraMap_eq_ofCoeff, map_zero]
            rw [Finset.sum_empty, hz0]
            exact isPureBosonic_ofCoeff (0 : A)
          | insert a S ha ihS =>
            rw [Finset.sum_insert ha]
            exact isPureBosonic_add
              (isPureBosonic_mul (isPureBosonic_ofCoeff _) (isPureBosonic_varX a)) ihS
        exact isPureBosonic_mul hi (hsum_bos Finset.univ)
      have hp_bos : IsPureBosonic (partialX j Pβ) := by
        rw [isPureBosonic_iff]
        intro idx'
        rw [partialX_coeff]
        obtain ⟨c, hc⟩ := isPureBosonic_iff.mp hPβ_bos (idx'.1, idx'.2 + Finsupp.single j 1)
        exact ⟨((idx'.2 j + 1 : ℕ) : A) * c, by rw [← hc, map_mul, Algebra.smul_def]⟩
      exact isPureBosonic_add (isPureBosonic_mul hqX_bos hPβ_bos) hp_bos
    have hhm_bos : IsPureBosonic (monomial (α, 0) 1 : FormalBRSTSeries A n m) := by
      rw [isPureBosonic_iff]
      intro idx'
      by_cases h : idx' = (α, 0)
      · subst h; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [monomial_coeff_of_ne h]⟩
    have hterm_eq : qX * monomial (α, β) u + partialX j (monomial (α, β) u) =
        (monomial (α, 0) 1 * (qX * Pβ + partialX j Pβ)) * ofGhost u := by
      rw [hmon_decomp, partialX_mul, partialX_ofGhost, mul_zero, add_zero,
        partialX_monomial_h, ← mul_assoc qX, ← mul_assoc qX, hqX_comm_h.eq,
        mul_assoc (monomial (α, 0) 1) qX Pβ, ← add_mul, ← mul_add]
    rw [hterm_eq, wickExpectation_mul_ofGhost B P (isPureBosonic_mul hhm_bos hqXP_bos) u,
      wickExpectation_monomial_h_mul]
    have hcore : wickExpectation B P (qX * Pβ + partialX j Pβ) = 0 := by
      rw [← hrewrite Pβ]
      exact wickExpectation_partialX_ibp_prod_varX hB hBdet P j s
    rw [hcore, mul_zero, zero_mul]

/-- **Proposition 4.7**: If $\theta \in R$, $D_a^j \in R_0$ are even (for instance in
$A[[X^1, \dots, X^{n+m}]]$), and $\rho$ is an invariant density under $D$, then for symmetric
invertible $B$,
$$\left\langle \sum_{j=1}^{n+m} D_a^j (\partial_j \theta) \rho \right\rangle_{B, P} =
  \left\langle \frac{1}{ih} \sum_{i, j = 1}^{n+m} B_{ij} X^i D_a^j \theta \rho
    \right\rangle_{B, P}.$$ -/
theorem wickExpectation_invariantDensity_ibp
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    (P : Matrix (Fin m) (Fin m) A) {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a j, D a j ∈ paritySubmodule 0) {ρ : FormalBRSTSeries A n m}
    (hρ : IsInvariantDensity D ρ) (a : Fin m) (θ : FormalBRSTSeries A n m) :
    wickExpectation B P (∑ j : Fin (n + m), D a j * partialX j θ * ρ) =
      wickExpectation B P
        ((invIH : FormalBRSTSeries A n m) *
          ∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * D a j * θ * ρ) := by
  have hleib : (∑ j : Fin (n + m), D a j * partialX j θ * ρ) =
      ∑ j : Fin (n + m), partialX j (θ * (D a j * ρ)) := by
    have hdiv := sum_partialX_mul_eq_zero_of_isInvariantDensity hρ a
    have hsum : (∑ j : Fin (n + m), partialX j (θ * (D a j * ρ))) =
        (∑ j : Fin (n + m), D a j * partialX j θ * ρ) +
          θ * ∑ j : Fin (n + m), partialX j (D a j * ρ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialX_mul]
      congr 1
      rw [← mul_assoc, (commute_of_mem_paritySubmodule_zero (hD a j) (partialX j θ)).symm.eq]
    rw [hsum, hdiv, mul_zero, add_zero]
  rw [hleib, map_sum]
  have hibp : ∀ j : Fin (n + m),
      wickExpectation B P (partialX j (θ * (D a j * ρ))) =
        wickExpectation B P
          ((invIH : FormalBRSTSeries A n m) *
            ∑ i : Fin (n + m), ofCoeff (B i j) * varX i * (θ * (D a j * ρ))) := by
    intro j
    have h0 := wickExpectation_partialX_ibp hB hBdet P j (θ * (D a j * ρ))
    rw [neg_mul, map_add, map_neg, neg_add_eq_zero] at h0
    exact h0.symm
  simp_rw [hibp]
  rw [← map_sum]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcommD : Commute (D a j) θ := commute_of_mem_paritySubmodule_zero (hD a j) θ
  calc ofCoeff (B i j) * varX i * (θ * (D a j * ρ))
      = ofCoeff (B i j) * varX i * ((θ * D a j) * ρ) := by rw [mul_assoc θ]
    _ = ofCoeff (B i j) * varX i * ((D a j * θ) * ρ) := by rw [hcommD.symm.eq]
    _ = ofCoeff (B i j) * varX i * D a j * θ * ρ := by simp only [mul_assoc]

end SymmetriesAndIntegrationByParts

end Papers.arxiv_2609_05872
