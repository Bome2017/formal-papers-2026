module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "The Moran--Hutchinson
   formula in semimetric spaces", arXiv:2608.16817, https://arxiv.org/abs/2608.16817v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16817.MoranHutchinson
public import Papers.arxiv_2608_16817.OpenHausdorffSeparation

/-!
# Necessity of the Open Set Condition in Semimetric Spaces

This module formalizes the second half of Section 5 of Kazuki Okamura,
*The Moran--Hutchinson formula in semimetric spaces* (`arXiv:2608.16817v1`), under standard Lean
axioms:
- Open $\varepsilon$-neighborhoods `epsNeighborhood` ($G_\varepsilon$), boundedness and finite
  diameter under normality, diameter cut-sets `diamCutSet` ($\Pi_b$),
  and overlapping cut-sets `overlapCutSet` ($\Gamma_\varepsilon(v)$).
- Uniform preimage ball containment `exists_ball_contains_preimage_overlapCutSet`.
- Uniform cardinality bound `overlapCutFinset_card_bounded` on $|\Gamma_\varepsilon(v)|$.
- Maximizer existence, translation equivariance `overlapCutFinset_append_eq_image_of_max`, and
  the set-distance separation inequality `semimetricSetDist_wordMap_attractor_ge_of_max`.
- Necessity of the open set condition `openSetCondition_of_semimetricHausdorffMeasure_pos` and
  its equivalence with positive $\alpha$-dimensional Hausdorff
  measure `openSetCondition_iff_semimetricHausdorffMeasure_pos`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_16817

/-! ### Neighborhoods $G_\varepsilon$, diameter cut-sets $\Pi_b$, and $\Gamma_\varepsilon(v)$ -/

section NeighborhoodAndCutSets

variable {X : Type*}

/-- The $\varepsilon$-neighborhood $G_\varepsilon(K) = \bigcup_{x \in K} B_c(x, \varepsilon)$ of
a subset $K \subseteq X$ with respect to the semimetric $c$. -/
def epsNeighborhood (c : X → X → ℝ) (K : Set X) (ε : ℝ) : Set X :=
  ⋃ x ∈ K, semimetricBall c x ε

/-- Equational unfolding of `epsNeighborhood`. -/
theorem epsNeighborhood_def (c : X → X → ℝ) (K : Set X) (ε : ℝ) :
    epsNeighborhood c K ε = ⋃ x ∈ K, semimetricBall c x ε := by rfl

/-- Pointwise membership characterization for `epsNeighborhood`. -/
@[simp]
theorem mem_epsNeighborhood_iff {c : X → X → ℝ} {K : Set X} {ε : ℝ} {y : X} :
    y ∈ epsNeighborhood c K ε ↔ ∃ x ∈ K, c x y < ε := by
  simp [epsNeighborhood_def]

/-- Every subset $K$ is contained in its $\varepsilon$-neighborhood for $\varepsilon > 0$. -/
theorem subset_epsNeighborhood {c : X → X → ℝ} (hc : IsSemimetric c) (K : Set X) {ε : ℝ}
    (hε : 0 < ε) : K ⊆ epsNeighborhood c K ε :=
  fun x hx ↦ mem_epsNeighborhood_iff.mpr ⟨x, hx, by simpa [hc.self x] using hε⟩

/-- Nonemptiness of `epsNeighborhood c K ε` when $K$ is nonempty and $\varepsilon > 0$. -/
theorem epsNeighborhood_nonempty {c : X → X → ℝ} (hc : IsSemimetric c) {K : Set X}
    (hK : K.Nonempty) {ε : ℝ} (hε : 0 < ε) : (epsNeighborhood c K ε).Nonempty :=
  let ⟨x, hx⟩ := hK
  ⟨x, subset_epsNeighborhood hc K hε hx⟩

/-- In a normal semimetric space, the $\varepsilon$-neighborhood of any semimetric-bounded set is
semimetric-bounded. -/
theorem isSemimetricBounded_epsNeighborhood {c : X → X → ℝ} (hnorm : IsNormalSemimetric c)
    {K : Set X} (hK : IsSemimetricBounded c K) (ε : ℝ) :
    IsSemimetricBounded c (epsNeighborhood c K ε) := by
  obtain ⟨x₀, r₀, hr₀, hK_sub⟩ := isSemimetricBounded_iff.mp hK
  have hmod_lt : semimetricTriangleModulus c r₀ ε < ⊤ := hnorm r₀ ε
  let R : ℝ := (semimetricTriangleModulus c r₀ ε).toReal + 1
  refine isSemimetricBounded_iff.mpr ⟨x₀, R, by positivity, fun y hy ↦ ?_⟩
  obtain ⟨x, hxK, hxy⟩ := mem_epsNeighborhood_iff.mp hy
  have hx0x : c x₀ x < r₀ := mem_semimetricBall_iff.mp (hK_sub hxK)
  have hle : ENNReal.ofReal (c x₀ y) ≤ semimetricTriangleModulus c r₀ ε :=
    ofReal_le_semimetricTriangleModulus hx0x.le hxy.le
  rw [mem_semimetricBall_iff]
  exact lt_add_of_le_of_pos ((ENNReal.ofReal_le_iff_le_toReal hmod_lt.ne).mp hle) zero_lt_one

/-- In a normal semimetric space, the $\varepsilon$-neighborhood of any semimetric-bounded set has
finite semimetric diameter. -/
theorem semimetricDiam_epsNeighborhood_lt_top {c : X → X → ℝ} (hc : IsSemimetric c)
    (hnorm : IsNormalSemimetric c) {K : Set X} (hK : IsSemimetricBounded c K) (ε : ℝ) :
    semimetricDiam c (epsNeighborhood c K ε) < ⊤ :=
  semimetricDiam_lt_top_of_isSemimetricBounded hc hnorm
    (isSemimetricBounded_epsNeighborhood hnorm hK ε)

/-- Monotonicity $\mathrm{diam}_c(K) \le \mathrm{diam}_c(G_\varepsilon(K))$ for
$\varepsilon > 0$. -/
theorem semimetricDiam_le_semimetricDiam_epsNeighborhood {c : X → X → ℝ} (hc : IsSemimetric c)
    (K : Set X) {ε : ℝ} (hε : 0 < ε) :
    semimetricDiam c K ≤ semimetricDiam c (epsNeighborhood c K ε) :=
  semimetricDiam_mono (subset_epsNeighborhood hc K hε)

private lemma isSemimetricBounded_of_nonemptyCompacts {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (hnorm : IsNormalSemimetric c)
    (K : @NonemptyCompacts X (semimetricTopology c)) : IsSemimetricBounded c (K : Set X) := by
  let _ : TopologicalSpace X := semimetricTopology c
  exact (isSemimetricBounded_iff_semimetricDiam_lt_top hc.isSemimetric hnorm K.nonempty).mpr
    (semimetricDiam_lt_top_of_isCompact hc hnorm K.isCompact)

private lemma semimetricDiam_epsNeighborhood_compacts_lt_top {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (hnorm : IsNormalSemimetric c)
    (K : @NonemptyCompacts X (semimetricTopology c)) (ε : ℝ) :
    semimetricDiam c (epsNeighborhood c (K : Set X) ε) < ⊤ :=
  semimetricDiam_epsNeighborhood_lt_top hc.isSemimetric hnorm
    (isSemimetricBounded_of_nonemptyCompacts hc hnorm K) ε

private lemma toReal_semimetricDiam_le_epsNeighborhood {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (hnorm : IsNormalSemimetric c)
    (K : @NonemptyCompacts X (semimetricTopology c)) {ε : ℝ} (hε0 : 0 < ε) :
    (semimetricDiam c (K : Set X)).toReal ≤
      (semimetricDiam c (epsNeighborhood c (K : Set X) ε)).toReal :=
  ENNReal.toReal_mono (semimetricDiam_epsNeighborhood_compacts_lt_top hc hnorm K ε).ne
    (semimetricDiam_le_semimetricDiam_epsNeighborhood hc.isSemimetric (K : Set X) hε0)

/-- Diameter cut-set $\Pi_b = \{\sigma \in \{1, \dots, \ell\}^* \mid \sigma \ne [] \land
r_\sigma \mathrm{diam}_c(K) \le b < r_{\sigma'} \mathrm{diam}_c(K)\}$. -/
noncomputable def diamCutSet (c : X → X → ℝ) (K : Set X) {ℓ : ℕ} (r : Fin ℓ → ℝ) (b : ℝ) :
    Set (List (Fin ℓ)) :=
  scaleCutSet r (b / (semimetricDiam c K).toReal)

/-- Equational unfolding of `diamCutSet`. -/
theorem diamCutSet_def (c : X → X → ℝ) (K : Set X) {ℓ : ℕ} (r : Fin ℓ → ℝ) (b : ℝ) :
    diamCutSet c K r b = scaleCutSet r (b / (semimetricDiam c K).toReal) := by rfl

/-- Membership characterization for `diamCutSet` when $0 < \mathrm{diam}_c(K) < \infty$. -/
theorem mem_diamCutSet_iff {c : X → X → ℝ} {K : Set X} {ℓ : ℕ} {r : Fin ℓ → ℝ} {b : ℝ}
    (hdiam_pos : 0 < semimetricDiam c K) (hdiam_lt : semimetricDiam c K < ⊤)
    {σ : List (Fin ℓ)} :
    σ ∈ diamCutSet c K r b ↔
      σ ≠ [] ∧ wordProd r σ * (semimetricDiam c K).toReal ≤ b ∧
        b < wordProd r σ.dropLast * (semimetricDiam c K).toReal :=
  mem_scaleCutSet_div_iff (ENNReal.toReal_pos hdiam_pos.ne' hdiam_lt.ne)

/-- Finiteness of `diamCutSet` when $r_j \in (0, 1)$. -/
theorem finite_diamCutSet (c : X → X → ℝ) (K : Set X) {ℓ : ℕ} {r : Fin ℓ → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (b : ℝ) :
    (diamCutSet c K r b).Finite :=
  finite_scaleCutSet hr0 hr1 (b / (semimetricDiam c K).toReal)

/-- `Finset` realization of `diamCutSet` when $r_j \in (0, 1)$. -/
noncomputable def diamCutFinset (c : X → X → ℝ) (K : Set X) {ℓ : ℕ} {r : Fin ℓ → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (b : ℝ) : Finset (List (Fin ℓ)) :=
  scaleCutFinset hr0 hr1 (b / (semimetricDiam c K).toReal)

/-- Equational unfolding of `diamCutFinset`. -/
theorem diamCutFinset_def (c : X → X → ℝ) (K : Set X) {ℓ : ℕ} {r : Fin ℓ → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (b : ℝ) :
    diamCutFinset c K hr0 hr1 b = scaleCutFinset hr0 hr1 (b / (semimetricDiam c K).toReal) := by
  rfl

/-- Membership in `diamCutFinset` agrees with membership in `diamCutSet`. -/
@[simp]
theorem mem_diamCutFinset_iff {c : X → X → ℝ} {K : Set X} {ℓ : ℕ} {r : Fin ℓ → ℝ}
    {hr0 : ∀ j, 0 < r j} {hr1 : ∀ j, r j < 1} {b : ℝ} {σ : List (Fin ℓ)} :
    σ ∈ diamCutFinset c K hr0 hr1 b ↔ σ ∈ diamCutSet c K r b := by
  simp [diamCutFinset_def, diamCutSet_def]

/-- Coercion of `diamCutFinset` to `Set (List (Fin ℓ))` equals `diamCutSet`. -/
@[simp]
theorem coe_diamCutFinset (c : X → X → ℝ) (K : Set X) {ℓ : ℕ} {r : Fin ℓ → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (b : ℝ) :
    (diamCutFinset c K hr0 hr1 b : Set (List (Fin ℓ))) = diamCutSet c K r b := by
  simp [diamCutFinset_def, diamCutSet_def]

/-- When $0 < b < \mathrm{diam}_c(K) < \infty$ and $r_j \in (0, 1)$, `diamCutSet c K r b` is a
minimal cut-set. -/
theorem isMinimalCutSet_diamCutSet {c : X → X → ℝ} {K : Set X} {ℓ : ℕ} [NeZero ℓ]
    {r : Fin ℓ → ℝ} (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) {b : ℝ} (hb : 0 < b)
    (hdiam_pos : 0 < semimetricDiam c K) (hdiam_lt : semimetricDiam c K < ⊤)
    (hb_lt : ENNReal.ofReal b < semimetricDiam c K) :
    IsMinimalCutSet (diamCutSet c K r b) := by
  have hD_pos : 0 < (semimetricDiam c K).toReal := ENNReal.toReal_pos hdiam_pos.ne' hdiam_lt.ne
  have hb_lt_D : b < (semimetricDiam c K).toReal := by
    rw [← ENNReal.ofReal_toReal hdiam_lt.ne] at hb_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hD_pos).mp hb_lt
  rw [diamCutSet_def]
  exact isMinimalCutSet_scaleCutSet hr0 hr1 (div_pos hb hD_pos) ((div_lt_one hD_pos).mpr hb_lt_D)

/-- Nonemptiness of `diamCutSet c K r b` for $b > 0$ and $0 < \mathrm{diam}_c(K) < \infty$ is
equivalent to $b < \mathrm{diam}_c(K)$. -/
theorem diamCutSet_nonempty_iff {c : X → X → ℝ} {K : Set X} {ℓ : ℕ} [NeZero ℓ]
    {r : Fin ℓ → ℝ} (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) {b : ℝ} (hb : 0 < b)
    (hdiam_pos : 0 < semimetricDiam c K) (hdiam_lt : semimetricDiam c K < ⊤) :
    (diamCutSet c K r b).Nonempty ↔ ENNReal.ofReal b < semimetricDiam c K := by
  have hD_pos : 0 < (semimetricDiam c K).toReal := ENNReal.toReal_pos hdiam_pos.ne' hdiam_lt.ne
  rw [diamCutSet_def, scaleCutSet_nonempty_iff hr0 hr1 (div_pos hb hD_pos), div_lt_one hD_pos]
  conv_rhs => rw [← ENNReal.ofReal_toReal hdiam_lt.ne, ENNReal.ofReal_lt_ofReal_iff hD_pos]

/-- The overlapping cut-set $\Gamma_\varepsilon(v) = \{\sigma \in
\Pi_{\mathrm{diam}_c(f_v(G_\varepsilon))} \mid f_\sigma(K) \cap f_v(G_\varepsilon) \ne
\emptyset\}$. -/
noncomputable def overlapCutSet (c : X → X → ℝ) {ℓ : ℕ} (f : Fin ℓ → X → X) (r : Fin ℓ → ℝ)
    (K : Set X) (ε : ℝ) (v : List (Fin ℓ)) : Set (List (Fin ℓ)) :=
  {σ ∈ diamCutSet c K r (wordProd r v * (semimetricDiam c (epsNeighborhood c K ε)).toReal) |
    (wordMap f σ '' K ∩ wordMap f v '' epsNeighborhood c K ε).Nonempty}

/-- Equational unfolding of `overlapCutSet`. -/
theorem overlapCutSet_def (c : X → X → ℝ) {ℓ : ℕ} (f : Fin ℓ → X → X) (r : Fin ℓ → ℝ)
    (K : Set X) (ε : ℝ) (v : List (Fin ℓ)) :
    overlapCutSet c f r K ε v =
      {σ ∈ diamCutSet c K r (wordProd r v * (semimetricDiam c (epsNeighborhood c K ε)).toReal) |
        (wordMap f σ '' K ∩ wordMap f v '' epsNeighborhood c K ε).Nonempty} := by rfl

/-- Membership characterization for `overlapCutSet`. -/
@[simp]
theorem mem_overlapCutSet_iff {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ}
    {K : Set X} {ε : ℝ} {v σ : List (Fin ℓ)} :
    σ ∈ overlapCutSet c f r K ε v ↔
      σ ∈ diamCutSet c K r (wordProd r v * (semimetricDiam c (epsNeighborhood c K ε)).toReal) ∧
        (wordMap f σ '' K ∩ wordMap f v '' epsNeighborhood c K ε).Nonempty := by rfl

/-- Finiteness of `overlapCutSet` when $r_j \in (0, 1)$. -/
theorem finite_overlapCutSet (c : X → X → ℝ) {ℓ : ℕ} (f : Fin ℓ → X → X) {r : Fin ℓ → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (K : Set X) (ε : ℝ) (v : List (Fin ℓ)) :
    (overlapCutSet c f r K ε v).Finite :=
  (finite_diamCutSet c K hr0 hr1 _).subset fun _ h ↦ (mem_overlapCutSet_iff.mp h).1

/-- `Finset` realization of `overlapCutSet` when $r_j \in (0, 1)$. -/
noncomputable def overlapCutFinset (c : X → X → ℝ) {ℓ : ℕ} (f : Fin ℓ → X → X)
    {r : Fin ℓ → ℝ} (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (K : Set X) (ε : ℝ)
    (v : List (Fin ℓ)) : Finset (List (Fin ℓ)) :=
  (finite_overlapCutSet c f hr0 hr1 K ε v).toFinset

/-- Equational unfolding of `overlapCutFinset`. -/
theorem overlapCutFinset_def (c : X → X → ℝ) {ℓ : ℕ} (f : Fin ℓ → X → X) {r : Fin ℓ → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (K : Set X) (ε : ℝ) (v : List (Fin ℓ)) :
    overlapCutFinset c f hr0 hr1 K ε v =
      (finite_overlapCutSet c f hr0 hr1 K ε v).toFinset := by rfl

/-- Membership in `overlapCutFinset` agrees with membership in `overlapCutSet`. -/
@[simp]
theorem mem_overlapCutFinset_iff {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X}
    {r : Fin ℓ → ℝ} {hr0 : ∀ j, 0 < r j} {hr1 : ∀ j, r j < 1} {K : Set X} {ε : ℝ}
    {v σ : List (Fin ℓ)} :
    σ ∈ overlapCutFinset c f hr0 hr1 K ε v ↔ σ ∈ overlapCutSet c f r K ε v := by
  rw [overlapCutFinset_def, Set.Finite.mem_toFinset]

/-- Coercion of `overlapCutFinset` to `Set (List (Fin ℓ))` equals `overlapCutSet`. -/
@[simp]
theorem coe_overlapCutFinset (c : X → X → ℝ) {ℓ : ℕ} (f : Fin ℓ → X → X) {r : Fin ℓ → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) (K : Set X) (ε : ℝ) (v : List (Fin ℓ)) :
    (overlapCutFinset c f hr0 hr1 K ε v : Set (List (Fin ℓ))) = overlapCutSet c f r K ε v := by
  rw [overlapCutFinset_def, Set.Finite.coe_toFinset]

end NeighborhoodAndCutSets

/-! ### Uniform preimage containment and boundedness of $|\Gamma_\varepsilon(v)|$ -/

section UniformContainmentAndCardinality

variable {X : Type*}

/-- Uniform preimage ball containment: there exists $R_0 > 0$
depending only on $(X, c)$ and $K$ (and independent of $\varepsilon \in (0, 1)$, $x \in K$, $v$,
and $\sigma$) such that $f_v^{-1}(f_\sigma(K)) \subseteq B_c(x, R_0)$ for every
$\sigma \in \Gamma_\varepsilon(v)$. -/
theorem exists_ball_contains_preimage_overlapCutSet {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (hnorm : IsNormalSemimetric c) {ℓ : ℕ}
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hdiam_pos : 0 < semimetricDiam c (K : Set X)) :
    ∃ R₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε < 1 → ∀ x ∈ (K : Set X), ∀ v σ : List (Fin ℓ),
      σ ∈ overlapCutSet c f r (K : Set X) ε v →
      wordMap f v ⁻¹' (wordMap f σ '' (K : Set X)) ⊆ semimetricBall c x R₀ := by
  let _ : TopologicalSpace X := semimetricTopology c
  have hdiam_lt : semimetricDiam c (K : Set X) < ⊤ :=
    semimetricDiam_lt_top_of_isCompact hc hnorm K.isCompact
  let D : ℝ := (semimetricDiam c (K : Set X)).toReal
  have hD_pos : 0 < D := ENNReal.toReal_pos hdiam_pos.ne' hdiam_lt.ne
  have hD_eq : ENNReal.ofReal D = semimetricDiam c (K : Set X) :=
    ENNReal.ofReal_toReal hdiam_lt.ne
  have hm1_lt : semimetricTriangleModulus c D 1 < ⊤ := hnorm D 1
  let R₁ : ℝ := (semimetricTriangleModulus c D 1).toReal
  have hm2_lt : semimetricTriangleModulus c 1 R₁ < ⊤ := hnorm 1 R₁
  let R₂ : ℝ := max R₁ (semimetricTriangleModulus c 1 R₁).toReal
  have hm3_lt : semimetricTriangleModulus c R₂ R₂ < ⊤ := hnorm R₂ R₂
  let R₀ : ℝ := 1 + (semimetricTriangleModulus c R₂ R₂).toReal
  refine ⟨R₀, by positivity, fun {ε} _ hε1 x hxK v σ hσ y' hy' ↦ ?_⟩
  obtain ⟨hσ_cut, z, hzσ, z', hz'G, rfl⟩ := mem_overlapCutSet_iff.mp hσ
  let G := epsNeighborhood c (K : Set X) ε
  let DG : ℝ := (semimetricDiam c G).toReal
  have hK_le_D : ∀ {u₁ u₂ : X}, u₁ ∈ (K : Set X) → u₂ ∈ (K : Set X) → c u₁ u₂ ≤ D :=
    fun hu₁ hu₂ ↦ (ENNReal.ofReal_le_ofReal_iff hD_pos.le).mp
      (hD_eq ▸ ofReal_le_semimetricDiam hu₁ hu₂)
  have hG_diam_le : semimetricDiam c G ≤ semimetricTriangleModulus c 1 R₁ := by
    refine semimetricDiam_le_iff.mpr fun a ha b hb ↦ ?_
    obtain ⟨xa, hxaK, hxa⟩ := mem_epsNeighborhood_iff.mp ha
    obtain ⟨xb, hxbK, hxb⟩ := mem_epsNeighborhood_iff.mp hb
    have hxab : c xa b ≤ R₁ := (ENNReal.ofReal_le_iff_le_toReal hm1_lt.ne).mp
      (ofReal_le_semimetricTriangleModulus (hK_le_D hxaK hxbK) (hxb.trans hε1).le)
    have haxa : c a xa ≤ 1 := by
      rw [hc.isSemimetric.comm]; exact (hxa.trans hε1).le
    exact ofReal_le_semimetricTriangleModulus haxa hxab
  have hDG_le : DG ≤ R₂ :=
    ((ENNReal.toReal_mono hm2_lt.ne) hG_diam_le).trans (le_max_right _ _)
  obtain ⟨u₁, hu₁K, hu₁_eq⟩ := hy'
  obtain ⟨u₂, hu₂K, hu₂_eq⟩ := hzσ
  have hrv_pos : 0 < wordProd r v := wordProd_pos hsim.ratio_pos v
  have hcut_le := (mem_diamCutSet_iff hdiam_pos hdiam_lt).mp hσ_cut |>.2.1
  have hcy'z' : c y' z' ≤ R₂ := by
    have hmul_le : wordProd r v * c y' z' ≤ wordProd r v * DG := by
      calc wordProd r v * c y' z' = c (wordMap f v y') (wordMap f v z') :=
            (wordMap_similitude hsim v y' z').symm
        _ = c (wordMap f σ u₁) (wordMap f σ u₂) := by rw [hu₁_eq, hu₂_eq]
        _ = wordProd r σ * c u₁ u₂ := wordMap_similitude hsim σ u₁ u₂
        _ ≤ wordProd r σ * D :=
            mul_le_mul_of_nonneg_left (hK_le_D hu₁K hu₂K) (wordProd_pos hsim.ratio_pos σ).le
        _ ≤ wordProd r v * DG := hcut_le
    exact (le_of_mul_le_mul_left hmul_le hrv_pos).trans hDG_le
  obtain ⟨xz, hxzK, hxz⟩ := mem_epsNeighborhood_iff.mp hz'G
  have hcz'x : c z' x ≤ R₂ := by
    have hcxz' : c x z' ≤ R₁ := (ENNReal.ofReal_le_iff_le_toReal hm1_lt.ne).mp
      (ofReal_le_semimetricTriangleModulus (hK_le_D hxK hxzK) (hxz.trans hε1).le)
    rw [hc.isSemimetric.comm]
    exact hcxz'.trans (le_max_left _ _)
  have hcy'x : c y' x ≤ (semimetricTriangleModulus c R₂ R₂).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hm3_lt.ne).mp
      (ofReal_le_semimetricTriangleModulus hcy'z' hcz'x)
  rw [mem_semimetricBall_iff, hc.isSemimetric.comm]
  exact lt_add_of_pos_of_le zero_lt_one hcy'x

/-- Uniform bound $\sup_v |\Gamma_\varepsilon(v)| < \infty$ under strong regularity, normality,
completeness, geometric doubling, and $\mathcal{H}^\alpha(K) > 0$. -/
theorem overlapCutFinset_card_bounded {c : X → X → ℝ}
    (hstrong : IsStronglyRegularSemimetric c) (hnorm : IsNormalSemimetric c)
    (hcomp : IsSemimetricComplete c) (hdoub : IsSemimetricDoubling c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1)
    (hH_pos : 0 < semimetricHausdorffMeasure c α (K : Set X))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ M : ℕ, ∀ v : List (Fin ℓ),
      (overlapCutFinset c f hsim.ratio_pos hsim.ratio_lt_one (K : Set X) ε v).card ≤ M := by
  classical
  let _ : TopologicalSpace X := semimetricTopology c
  let hc := hstrong.isRegularSemimetric
  have hdiam_pos : 0 < semimetricDiam c (K : Set X) :=
    semimetricDiam_pos_of_semimetricHausdorffMeasure_pos hα_pos hH_pos
  have hdiam_lt : semimetricDiam c (K : Set X) < ⊤ :=
    semimetricDiam_lt_top_of_isCompact hc hnorm K.isCompact
  let D : ℝ := (semimetricDiam c (K : Set X)).toReal
  have hD_pos : 0 < D := ENNReal.toReal_pos hdiam_pos.ne' hdiam_lt.ne
  let DG : ℝ := (semimetricDiam c (epsNeighborhood c (K : Set X) ε)).toReal
  have hD_le_DG : D ≤ DG := toReal_semimetricDiam_le_epsNeighborhood hc hnorm K hε0
  obtain ⟨δ, hδ_pos, hsep⟩ :=
    exists_pos_hausdorffSemimetric_wordMap_sep hc hnorm hsim hK hα_pos hα_sum hH_pos
  obtain ⟨x₀, hx₀K⟩ := K.nonempty
  obtain ⟨R₀, hR₀_pos, hpre_sub⟩ :=
    exists_ball_contains_preimage_overlapCutSet hc hnorm hsim hdiam_pos
  have _ : T2Space X := t2Space_semimetricTopology hc
  let E : Set X := closure (semimetricBall c x₀ R₀)
  have hE_ne : E.Nonempty :=
    ⟨x₀, subset_closure (mem_semimetricBall_self hc.isSemimetric x₀ hR₀_pos)⟩
  have hE_cpt : IsCompact E :=
    isCompact_closure_semimetricBall_of_doubling hc hnorm hcomp hdoub x₀ R₀
  obtain ⟨_, hreg_H, htb_H⟩ :=
    nonemptyClosedSubsets_regular_and_totallyBounded hc hnorm hE_ne hE_cpt
  have hrmin_pos : 0 < minRatio r := minRatio_pos hsim.ratio_pos
  obtain ⟨η, hη_pos, htri_H⟩ := hreg_H.exists_lt (mul_pos hδ_pos hrmin_pos)
  obtain ⟨s, _, hs_cov⟩ := isSemimetricTotallyBounded_iff.mp htb_H η hη_pos
  refine ⟨s.card, fun v ↦ ?_⟩
  let P := overlapCutFinset c f hsim.ratio_pos hsim.ratio_lt_one (K : Set X) ε v
  let toSub : {σ // σ ∈ P} → NonemptyClosedSubsets c E := fun σ ↦
    { carrier := wordMap f v ⁻¹' (wordMap f σ.1 '' (K : Set X))
      nonempty := by
        obtain ⟨y, hy⟩ := K.nonempty
        obtain ⟨z, hz⟩ := wordMap_surjective hsim.surjective v (wordMap f σ.1 y)
        exact ⟨z, by rw [mem_preimage, hz]; exact mem_image_of_mem _ hy⟩
      subset := (hpre_sub hε0 hε1 x₀ hx₀K v σ.1 (mem_overlapCutFinset_iff.mp σ.2)).trans
        subset_closure
      isClosed := (K.isCompact.image
        (wordMap_continuous hc (fun j ↦ hsim.isSemimetricPhiContraction j) σ.1)).isClosed.preimage
        (wordMap_continuous hc (fun j ↦ hsim.isSemimetricPhiContraction j) v) }
  have hcov_σ : ∀ σ : {σ // σ ∈ P}, ∃ A : {A // A ∈ s},
      hausdorffSemimetricOnClosed c E A.1 (toSub σ) < η := fun σ ↦ by
    obtain ⟨A, hAs, hAd⟩ := mem_iUnion₂.mp (hs_cov (mem_univ (toSub σ)))
    exact ⟨⟨A, hAs⟩, mem_semimetricBall_iff.mp hAd⟩
  choose g hg using hcov_σ
  have hg_inj : Function.Injective g := by
    intro ⟨σ, hσP⟩ ⟨τ, hτP⟩ hgeq
    by_contra hne
    have hne' : σ ≠ τ := fun h ↦ hne (Subtype.ext h)
    have hσ_mem := mem_overlapCutFinset_iff.mp hσP
    have hτ_mem := mem_overlapCutFinset_iff.mp hτP
    have hσ_cut := (mem_overlapCutSet_iff.mp hσ_mem).1
    have hτ_cut := (mem_overlapCutSet_iff.mp hτ_mem).1
    have hrv_pos : 0 < wordProd r v := wordProd_pos hsim.ratio_pos v
    have hDG_pos : 0 < DG := hD_pos.trans_le hD_le_DG
    have hb_lt : ENNReal.ofReal (wordProd r v * DG) < semimetricDiam c (K : Set X) :=
      (diamCutSet_nonempty_iff hsim.ratio_pos hsim.ratio_lt_one (mul_pos hrv_pos hDG_pos)
        hdiam_pos hdiam_lt).mp ⟨σ, hσ_cut⟩
    have hmin_cut := isMinimalCutSet_diamCutSet hsim.ratio_pos hsim.ratio_lt_one
      (mul_pos hrv_pos hDG_pos) hdiam_pos hdiam_lt hb_lt
    have hinc : WordsIncomparable σ τ := hmin_cut.wordsIncomparable hσ_cut hτ_cut hne'
    have hθ_pos : 0 < wordProd r v * DG / D := div_pos (mul_pos hrv_pos hDG_pos) hD_pos
    have hτ_gt := mul_minRatio_lt_wordProd_of_mem_scaleCutSet hsim.ratio_pos hθ_pos hτ_cut
    have hσ_le : wordProd r σ ≤ wordProd r v * DG / D := (mem_scaleCutSet_iff.mp hσ_cut).2.1
    have hr_cmp : minRatio r * wordProd r σ < wordProd r τ :=
      (mul_le_mul_of_nonneg_left hσ_le hrmin_pos.le).trans_lt
        (by rw [mul_comm]; exact hτ_gt)
    have hσ_gt := mul_minRatio_lt_wordProd_of_mem_scaleCutSet hsim.ratio_pos hθ_pos hσ_cut
    have hratio_gt : minRatio r < wordProd r σ / wordProd r v := by
      have h1 : wordProd r v * (DG / D) * minRatio r < wordProd r σ := by
        simpa [mul_div_assoc'] using hσ_gt
      have h1_le : 1 ≤ DG / D := (one_le_div hD_pos).mpr hD_le_DG
      have h2 : wordProd r v * minRatio r ≤ wordProd r v * (DG / D) * minRatio r := by
        nlinarith [mul_pos hrv_pos hrmin_pos]
      exact (lt_div_iff₀ hrv_pos).mpr (by linarith)
    have hdH_ge : δ * minRatio r ≤
        hausdorffSemimetricOnClosed c E (toSub ⟨σ, hσP⟩) (toSub ⟨τ, hτP⟩) := by
      rw [hausdorffSemimetricOnClosed_apply]
      change δ * minRatio r ≤ hausdorffSemimetric c
        (wordMap f v ⁻¹' (wordMap f σ '' (K : Set X)))
        (wordMap f v ⁻¹' (wordMap f τ '' (K : Set X)))
      rw [hausdorffSemimetric_preimage_wordMap_eq hsim v]
      have hsep_st := hsep hinc hr_cmp
      calc δ * minRatio r ≤ δ * (wordProd r σ / wordProd r v) :=
            mul_le_mul_of_nonneg_left hratio_gt.le hδ_pos.le
        _ = (wordProd r v)⁻¹ * (δ * wordProd r σ) := by field_simp [hrv_pos.ne']
        _ ≤ (wordProd r v)⁻¹ * hausdorffSemimetric c
              (wordMap f σ '' (K : Set X)) (wordMap f τ '' (K : Set X)) :=
            mul_le_mul_of_nonneg_left hsep_st (inv_pos.mpr hrv_pos).le
    have htri_lt : hausdorffSemimetricOnClosed c E (toSub ⟨σ, hσP⟩) (toSub ⟨τ, hτP⟩) <
        δ * minRatio r := by
      refine htri_H (toSub ⟨σ, hσP⟩) (g ⟨σ, hσP⟩).1 (toSub ⟨τ, hτP⟩) ?_ ?_
      · rw [hreg_H.isSemimetric.comm]; exact hg ⟨σ, hσP⟩
      · rw [hgeq]; exact hg ⟨τ, hτP⟩
    linarith
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hg_inj

/-- Boundedness above of the range of $|\Gamma_\varepsilon(v)|$ over all $v \in
\{1, \dots, \ell\}^*$. -/
theorem bddAbove_range_overlapCutFinset_card {c : X → X → ℝ}
    (hstrong : IsStronglyRegularSemimetric c) (hnorm : IsNormalSemimetric c)
    (hcomp : IsSemimetricComplete c) (hdoub : IsSemimetricDoubling c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1)
    (hH_pos : 0 < semimetricHausdorffMeasure c α (K : Set X))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    BddAbove (Set.range fun v : List (Fin ℓ) ↦
      (overlapCutFinset c f hsim.ratio_pos hsim.ratio_lt_one (K : Set X) ε v).card) := by
  obtain ⟨M, hM⟩ := overlapCutFinset_card_bounded hstrong hnorm hcomp hdoub hsim hK hα_pos hα_sum
    hH_pos hε0 hε1
  exact ⟨M, fun _ ⟨v, hv⟩ ↦ hv ▸ hM v⟩

end UniformContainmentAndCardinality

/-! ### Maximizer $v_0$, separation inequality, and necessity of the open set condition -/

section SeparationAndOpenSetNecessity

variable {X : Type*}

/-- Existence of a word $v_0$ maximizing $|\Gamma_\varepsilon(v)|$, together with
$|\Gamma_\varepsilon(v_0)| \ge 1$. -/
theorem exists_maximizer_overlapCutFinset_card {c : X → X → ℝ}
    (hstrong : IsStronglyRegularSemimetric c) (hnorm : IsNormalSemimetric c)
    (hcomp : IsSemimetricComplete c) (hdoub : IsSemimetricDoubling c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1)
    (hH_pos : 0 < semimetricHausdorffMeasure c α (K : Set X))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ v₀ : List (Fin ℓ),
      1 ≤ (overlapCutFinset c f hsim.ratio_pos hsim.ratio_lt_one (K : Set X) ε v₀).card ∧
      ∀ v : List (Fin ℓ),
        (overlapCutFinset c f hsim.ratio_pos hsim.ratio_lt_one (K : Set X) ε v).card ≤
          (overlapCutFinset c f hsim.ratio_pos hsim.ratio_lt_one (K : Set X) ε v₀).card := by
  let _ : TopologicalSpace X := semimetricTopology c
  let hc := hstrong.isRegularSemimetric
  have hdiam_pos : 0 < semimetricDiam c (K : Set X) :=
    semimetricDiam_pos_of_semimetricHausdorffMeasure_pos hα_pos hH_pos
  have hdiam_lt : semimetricDiam c (K : Set X) < ⊤ :=
    semimetricDiam_lt_top_of_isCompact hc hnorm K.isCompact
  let D : ℝ := (semimetricDiam c (K : Set X)).toReal
  have hD_pos : 0 < D := ENNReal.toReal_pos hdiam_pos.ne' hdiam_lt.ne
  let DG : ℝ := (semimetricDiam c (epsNeighborhood c (K : Set X) ε)).toReal
  have hD_le_DG : D ≤ DG := toReal_semimetricDiam_le_epsNeighborhood hc hnorm K hε0
  have hDG_pos : 0 < DG := hD_pos.trans_le hD_le_DG
  have htend : Tendsto (fun n : ℕ ↦ maxRatio r ^ n * DG) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (maxRatio_pos hsim.ratio_pos).le
      (maxRatio_lt_one hsim.ratio_lt_one)).mul_const DG
  obtain ⟨n, hn_lt⟩ := (htend.eventually (Iio_mem_nhds hD_pos)).exists
  let v : List (Fin ℓ) := List.replicate n 0
  have hrv_DG_lt : wordProd r v * DG < D := by
    have hw_le : wordProd r v ≤ maxRatio r ^ n := by
      simpa [v] using wordProd_le_pow_maxRatio (fun j ↦ (hsim.ratio_pos j).le) v
    exact (mul_le_mul_of_nonneg_right hw_le hDG_pos.le).trans_lt hn_lt
  have hrv_pos : 0 < wordProd r v := wordProd_pos hsim.ratio_pos v
  have hb_lt : ENNReal.ofReal (wordProd r v * DG) < semimetricDiam c (K : Set X) := by
    rw [← ENNReal.ofReal_toReal hdiam_lt.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr hrv_DG_lt
  have hmin_cut := isMinimalCutSet_diamCutSet hsim.ratio_pos hsim.ratio_lt_one
    (mul_pos hrv_pos hDG_pos) hdiam_pos hdiam_lt hb_lt
  let ξ : ℕ → Fin ℓ := fun k ↦ if hk : k < v.length then v[k] else 0
  have hvξ : IsWordPrefixOfSeq v ξ :=
    isWordPrefixOfSeq_iff_forall.mpr fun ⟨k, hk⟩ ↦ by simp [ξ, hk]
  obtain ⟨v', hv'_cut, hv'ξ⟩ := isCutSet_iff.mp (isMinimalCutSet_iff.mp hmin_cut).1 ξ
  have hv'_pref : v' <+: v := by
    rcases prefix_or_prefix_of_isWordPrefixOfSeq hv'ξ hvξ with h | h
    · exact h
    · obtain ⟨u, hu⟩ := h
      cases u with
      | nil => rw [List.append_nil] at hu; exact hu ▸ List.prefix_refl v'
      | cons a u' =>
        exfalso
        have hu_ne : a :: u' ≠ [] := List.cons_ne_nil a u'
        have hgt := ((mem_diamCutSet_iff hdiam_pos hdiam_lt).mp hv'_cut).2.2
        rw [← hu, List.dropLast_append_of_ne_nil hu_ne, wordProd_append] at hgt
        have hu_le : wordProd r (a :: u').dropLast ≤ 1 :=
          wordProd_le_one (fun j ↦ (hsim.ratio_pos j).le) (fun j ↦ (hsim.ratio_lt_one j).le) _
        have hle1 : wordProd r v * wordProd r (a :: u').dropLast * D ≤ wordProd r v * D := by
          nlinarith [mul_le_of_le_one_right hrv_pos.le hu_le, hD_pos]
        linarith [mul_le_mul_of_nonneg_left hD_le_DG hrv_pos.le]
  have hv'_over : v' ∈ overlapCutSet c f r (K : Set X) ε v := by
    refine mem_overlapCutSet_iff.mpr ⟨hv'_cut, ?_⟩
    obtain ⟨u, hu⟩ := hv'_pref
    obtain ⟨y, hyK⟩ := K.nonempty
    refine ⟨wordMap f v y, ?_, mem_image_of_mem _ (subset_epsNeighborhood hc.isSemimetric
      (K : Set X) hε0 hyK)⟩
    rw [← hu, wordMap_append, Function.comp_apply]
    exact mem_image_of_mem _ (wordMap_image_subset_attractor hK u (mem_image_of_mem _ hyK))
  have hv_card_ge : 1 ≤
      (overlapCutFinset c f hsim.ratio_pos hsim.ratio_lt_one (K : Set X) ε v).card :=
    Finset.card_pos.mpr ⟨v', mem_overlapCutFinset_iff.mpr hv'_over⟩
  let g : List (Fin ℓ) → ℕ := fun w ↦
    (overlapCutFinset c f hsim.ratio_pos hsim.ratio_lt_one (K : Set X) ε w).card
  have hbdd := bddAbove_range_overlapCutFinset_card hstrong hnorm hcomp hdoub hsim hK hα_pos
    hα_sum hH_pos hε0 hε1
  obtain ⟨v₀, hv₀⟩ := Nat.sSup_mem (s := Set.range g) ⟨g v, v, rfl⟩ hbdd
  refine ⟨v₀, ?_, fun w ↦ ?_⟩
  · calc 1 ≤ g v := hv_card_ge
      _ ≤ sSup (Set.range g) := le_csSup hbdd ⟨v, rfl⟩
      _ = g v₀ := hv₀.symm
  · calc g w ≤ sSup (Set.range g) := le_csSup hbdd ⟨w, rfl⟩
      _ = g v₀ := hv₀.symm

/-- Maximality translation identity $\Gamma_\varepsilon(\sigma v_0) = \{\sigma \tau \mid \tau \in
\Gamma_\varepsilon(v_0)\}$ for a maximizer $v_0$. -/
theorem overlapCutFinset_append_eq_image_of_max {c : X → X → ℝ} {ℓ : ℕ}
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (K : Set X) (ε : ℝ) {v₀ : List (Fin ℓ)} (σ : List (Fin ℓ))
    (hmax : (overlapCutFinset c f hr0 hr1 K ε (σ ++ v₀)).card ≤
      (overlapCutFinset c f hr0 hr1 K ε v₀).card) :
    overlapCutFinset c f hr0 hr1 K ε (σ ++ v₀) =
      (overlapCutFinset c f hr0 hr1 K ε v₀).image (σ ++ ·) := by
  have hsub : (overlapCutFinset c f hr0 hr1 K ε v₀).image (σ ++ ·) ⊆
      overlapCutFinset c f hr0 hr1 K ε (σ ++ v₀) := by
    intro w hw
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hτ_cut, y, hyτ, hyv₀⟩ := mem_overlapCutSet_iff.mp (mem_overlapCutFinset_iff.mp hτ)
    rw [mem_overlapCutFinset_iff, mem_overlapCutSet_iff]
    refine ⟨?_, wordMap f σ y, ?_, ?_⟩
    · rw [diamCutSet_def, mem_scaleCutSet_iff] at hτ_cut ⊢
      obtain ⟨hτ_ne, hτ_le, hτ_lt⟩ := hτ_cut
      refine ⟨List.append_ne_nil_of_right_ne_nil σ hτ_ne, ?_, ?_⟩
      · rw [wordProd_append, wordProd_append, mul_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hτ_le (wordProd_pos hr0 σ).le
      · rw [List.dropLast_append_of_ne_nil hτ_ne, wordProd_append, wordProd_append, mul_assoc,
          mul_div_assoc]
        exact mul_lt_mul_of_pos_left hτ_lt (wordProd_pos hr0 σ)
    · rw [wordMap_append, image_comp]; exact mem_image_of_mem _ hyτ
    · rw [wordMap_append, image_comp]; exact mem_image_of_mem _ hyv₀
  have hcard : (overlapCutFinset c f hr0 hr1 K ε (σ ++ v₀)).card ≤
      ((overlapCutFinset c f hr0 hr1 K ε v₀).image (σ ++ ·)).card := by
    rw [Finset.card_image_of_injective _ (fun _ _ ↦ List.append_cancel_left)]
    exact hmax
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- Separation inequality: for a maximizer $v_0$ with
$|\Gamma_\varepsilon(v_0)| \ge 1$ and any $i \ne j$, $\sigma \in \{1, \dots, \ell\}^*$,
$\mathrm{dist}_c(f_j(K), f_{i \sigma v_0}(K)) \ge \varepsilon r_{i \sigma v_0}$. -/
theorem semimetricSetDist_wordMap_attractor_ge_of_max {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    (hdiam_pos : 0 < semimetricDiam c (K : Set X)) {ε : ℝ} (hε0 : 0 < ε)
    {v₀ : List (Fin ℓ)}
    (hv₀_ne : 1 ≤ (overlapCutFinset c f hsim.ratio_pos hsim.ratio_lt_one
      (K : Set X) ε v₀).card)
    (hv₀_max : ∀ v : List (Fin ℓ),
      (overlapCutFinset c f hsim.ratio_pos hsim.ratio_lt_one (K : Set X) ε v).card ≤
        (overlapCutFinset c f hsim.ratio_pos hsim.ratio_lt_one (K : Set X) ε v₀).card)
    {i j : Fin ℓ} (hij : i ≠ j) (σ : List (Fin ℓ)) :
    ENNReal.ofReal (ε * wordProd r (i :: (σ ++ v₀))) ≤
      semimetricSetDist c (f j '' (K : Set X))
        (wordMap f (i :: (σ ++ v₀)) '' (K : Set X)) := by
  let _ : TopologicalSpace X := semimetricTopology c
  let w₀ : List (Fin ℓ) := i :: (σ ++ v₀)
  have hw₀_eq : w₀ = (i :: σ) ++ v₀ := rfl
  have hdiam_lt : semimetricDiam c (K : Set X) < ⊤ :=
    semimetricDiam_lt_top_of_isCompact hc hnorm K.isCompact
  let D : ℝ := (semimetricDiam c (K : Set X)).toReal
  have hD_pos : 0 < D := ENNReal.toReal_pos hdiam_pos.ne' hdiam_lt.ne
  let G := epsNeighborhood c (K : Set X) ε
  let DG : ℝ := (semimetricDiam c G).toReal
  have hDG_pos : 0 < DG :=
    hD_pos.trans_le (toReal_semimetricDiam_le_epsNeighborhood hc hnorm K hε0)
  obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hv₀_ne
  have hτ₀_cut := (mem_overlapCutSet_iff.mp (mem_overlapCutFinset_iff.mp hτ₀)).1
  have hv₀_lt : ENNReal.ofReal (wordProd r v₀ * DG) < semimetricDiam c (K : Set X) :=
    (diamCutSet_nonempty_iff hsim.ratio_pos hsim.ratio_lt_one
      (mul_pos (wordProd_pos hsim.ratio_pos v₀) hDG_pos) hdiam_pos hdiam_lt).mp ⟨τ₀, hτ₀_cut⟩
  have hw₀_le_v₀ : wordProd r w₀ ≤ wordProd r v₀ := by
    have h1 : wordProd r (i :: σ) ≤ 1 :=
      wordProd_le_one (fun k ↦ (hsim.ratio_pos k).le) (fun k ↦ (hsim.ratio_lt_one k).le) (i :: σ)
    rw [hw₀_eq, wordProd_append]
    exact mul_le_of_le_one_left (wordProd_pos hsim.ratio_pos v₀).le h1
  have hw₀_lt : ENNReal.ofReal (wordProd r w₀ * DG) < semimetricDiam c (K : Set X) :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw₀_le_v₀ hDG_pos.le)).trans_lt hv₀_lt
  let P := diamCutSet c (K : Set X) r (wordProd r w₀ * DG)
  have hP_cut : IsCutSet P :=
    (isMinimalCutSet_iff.mp (isMinimalCutSet_diamCutSet hsim.ratio_pos hsim.ratio_lt_one
      (mul_pos (wordProd_pos hsim.ratio_pos w₀) hDG_pos) hdiam_pos hdiam_lt hw₀_lt)).1
  have himg_eq := overlapCutFinset_append_eq_image_of_max hsim.ratio_pos hsim.ratio_lt_one
    (K : Set X) ε (i :: σ) (hw₀_eq ▸ hv₀_max w₀)
  refine le_semimetricSetDist_iff.mpr fun y hy z hz ↦ ?_
  obtain ⟨x, hxK, rfl⟩ := hy
  let hφ := fun k : Fin ℓ ↦ hsim.isRightContinuousComparisonFunction k
  let hf := fun k : Fin ℓ ↦ hsim.isSemimetricPhiContraction k
  obtain ⟨ξ, hξ⟩ := (codingMap_continuous_and_surjective hc hnorm hφ hf hK).2 ⟨x, hxK⟩
  let ξ' : ℕ → Fin ℓ := fun k ↦ match k with | 0 => j | k + 1 => ξ k
  obtain ⟨w, hwP, hwξ'⟩ := isCutSet_iff.mp hP_cut ξ'
  have hw_ne : w ≠ [] := ((mem_diamCutSet_iff hdiam_pos hdiam_lt).mp hwP).1
  obtain ⟨a, τ, rfl⟩ := List.exists_cons_of_ne_nil hw_ne
  obtain ⟨ha_eq, hτξ⟩ := isWordPrefixOfSeq_cons.mp hwξ'
  have ha : a = j := ha_eq.symm
  subst ha
  have hτξ' : IsWordPrefixOfSeq τ ξ := hτξ
  have hx_mem : x ∈ wordMap f τ '' (K : Set X) := by
    have hshift :
        x = wordMap f τ (codingMap hc hnorm hφ hf hK (fun i ↦ ξ (i + τ.length)) : X) :=
      (congrArg Subtype.val hξ).symm.trans
        (codingMap_of_isWordPrefixOfSeq hc hnorm hφ hf hK hτξ')
    exact hshift ▸ mem_image_of_mem _ (codingMap hc hnorm hφ hf hK _).2
  have hy_mem : f a x ∈ wordMap f (a :: τ) '' (K : Set X) := by
    rw [wordMap_cons, image_comp]; exact mem_image_of_mem _ hx_mem
  have hdisj : wordMap f (a :: τ) '' (K : Set X) ∩ wordMap f w₀ '' G = ∅ := by
    have hnot : a :: τ ∉ overlapCutSet c f r (K : Set X) ε w₀ := by
      rw [← mem_overlapCutFinset_iff (hr0 := hsim.ratio_pos) (hr1 := hsim.ratio_lt_one),
        hw₀_eq, himg_eq, Finset.mem_image]
      rintro ⟨u, _, hu_eq⟩
      simp only [List.cons_append, List.cons.injEq] at hu_eq
      exact hij hu_eq.1
    contrapose! hnot
    exact mem_overlapCutSet_iff.mpr ⟨hwP, hnot⟩
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra! hlt
  obtain ⟨u₂, hu₂K, rfl⟩ := hz
  obtain ⟨u₁, hu₁⟩ := wordMap_surjective hsim.surjective w₀ (f a x)
  have hcu : wordProd r w₀ * c u₂ u₁ < ε * wordProd r w₀ := by
    rw [← wordMap_similitude hsim w₀ u₂ u₁, hu₁, hc.isSemimetric.comm]
    exact hlt
  have hu₁G : u₁ ∈ G := mem_epsNeighborhood_iff.mpr
    ⟨u₂, hu₂K, by nlinarith [wordProd_pos hsim.ratio_pos w₀]⟩
  have h_nonempty : f a x ∈ wordMap f (a :: τ) '' (K : Set X) ∩ wordMap f w₀ '' G :=
    ⟨hy_mem, u₁, hu₁G, hu₁⟩
  rw [hdisj] at h_nonempty
  exact h_nonempty

/-- **Theorem 5.1**: under strong regularity, normality,
completeness, geometric doubling, and a contracting surjective similitude system with
$\sum_{j=1}^\ell r_j^\alpha = 1$ ($\alpha > 0$), positivity $\mathcal{H}^\alpha(K) > 0$ implies
the open set condition. -/
theorem openSetCondition_of_semimetricHausdorffMeasure_pos {c : X → X → ℝ}
    (hstrong : IsStronglyRegularSemimetric c) (hnorm : IsNormalSemimetric c)
    (hcomp : IsSemimetricComplete c) (hdoub : IsSemimetricDoubling c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1)
    (hH_pos : 0 < semimetricHausdorffMeasure c α (K : Set X)) :
    OpenSetCondition c f := by
  let _ : TopologicalSpace X := semimetricTopology c
  obtain ⟨hc_semi, C₀, hC₀_pos, R₀, hR₀_pos, hmod⟩ := isStronglyRegularSemimetric_iff.mp hstrong
  let hc := hstrong.isRegularSemimetric
  have hdiam_pos : 0 < semimetricDiam c (K : Set X) :=
    semimetricDiam_pos_of_semimetricHausdorffMeasure_pos hα_pos hH_pos
  let C₁ : ℝ := max C₀ 2
  have hC₁_gt : 1 < C₁ := by dsimp [C₁]; exact one_lt_two.trans_le (le_max_right _ _)
  let R₁ : ℝ := min R₀ (1 / 2)
  have hR₁_pos : 0 < R₁ := lt_min hR₀_pos (by norm_num)
  let ε : ℝ := R₁ / 3
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    have : R₁ ≤ 1 / 2 := min_le_right _ _
    dsimp [ε]; linarith
  have hε_rad_lt : ε / (2 * C₁) < R₁ := by
    have h2C₁ : 2 < 2 * C₁ := by linarith
    dsimp [ε]
    calc R₁ / 3 / (2 * C₁) ≤ R₁ / 3 := div_le_self hε0.le (by linarith)
      _ < R₁ := by linarith
  obtain ⟨v₀, hv₀_ne, hv₀_max⟩ := exists_maximizer_overlapCutFinset_card hstrong hnorm hcomp
    hdoub hsim hK hα_pos hα_sum hH_pos hε0 hε1
  let G_star : Set X :=
    ⋃ x ∈ (K : Set X), semimetricInterior c (semimetricBall c x (ε / (2 * C₁)))
  let V : Set X := ⋃ σ : List (Fin ℓ), wordMap f (σ ++ v₀) '' G_star
  refine openSetCondition_iff.mpr ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x₀, hx₀K⟩ := K.nonempty
    obtain ⟨δ, hδ_pos, hball_sub⟩ :=
      exists_semimetricBall_subset_semimetricInterior hc (r := ε / (2 * C₁))
        (div_pos hε0 (by positivity))
    have hx₀_G : x₀ ∈ G_star := mem_iUnion₂.mpr
      ⟨x₀, hx₀K, hball_sub x₀ (mem_semimetricBall_self hc_semi x₀ hδ_pos)⟩
    exact ⟨wordMap f v₀ x₀, mem_iUnion.mpr ⟨[], by simpa using mem_image_of_mem _ hx₀_G⟩⟩
  · have hG_bdd : IsSemimetricBounded c (epsNeighborhood c (K : Set X) (ε / (2 * C₁))) :=
      isSemimetricBounded_epsNeighborhood hnorm
        (isSemimetricBounded_of_nonemptyCompacts hc hnorm K) _
    obtain ⟨x₀, R_b, hRb_pos, hG_sub⟩ := isSemimetricBounded_iff.mp hG_bdd
    refine isSemimetricBounded_iff.mpr ⟨x₀, R_b, hRb_pos, fun x hxV ↦ hG_sub ?_⟩
    obtain ⟨σ, y, hyG, rfl⟩ := mem_iUnion.mp hxV
    obtain ⟨z, hzK, hy_int⟩ := mem_iUnion₂.mp hyG
    have hy_ball : c z y < ε / (2 * C₁) :=
      mem_semimetricBall_iff.mp (semimetricInterior_subset c _ hy_int)
    have hprod_le : wordProd r (σ ++ v₀) ≤ 1 :=
      wordProd_le_one (fun j ↦ (hsim.ratio_pos j).le) (fun j ↦ (hsim.ratio_lt_one j).le) _
    refine mem_epsNeighborhood_iff.mpr
      ⟨wordMap f (σ ++ v₀) z, wordMap_image_subset_attractor hK (σ ++ v₀)
        (mem_image_of_mem _ hzK), ?_⟩
    rw [wordMap_similitude hsim (σ ++ v₀) z y]
    nlinarith [hc_semi.nonneg z y, hprod_le]
  · refine isOpen_iUnion fun σ ↦ wordMap_isOpenMap hc hsim (σ ++ v₀) G_star ?_
    exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_semimetricInterior hc _
  · intro x hx
    obtain ⟨j, u, huV, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨σ, y, hyG, rfl⟩ := mem_iUnion.mp huV
    refine mem_iUnion.mpr ⟨j :: σ, y, hyG, ?_⟩
    simp [List.cons_append, wordMap_cons, Function.comp_apply]
  · intro i j hij
    rw [Set.disjoint_left]
    rintro y ⟨u₁, hu₁V, rfl⟩ ⟨u₂, hu₂V, hy_eq⟩
    obtain ⟨σ, g₁, hg₁, rfl⟩ := mem_iUnion.mp hu₁V
    obtain ⟨τ, g₂, hg₂, hu₂_eq⟩ := mem_iUnion.mp hu₂V
    obtain ⟨z₁, hz₁K, hg₁_int⟩ := mem_iUnion₂.mp hg₁
    obtain ⟨z₂, hz₂K, hg₂_int⟩ := mem_iUnion₂.mp hg₂
    have hz₁_dist : c z₁ g₁ < ε / (2 * C₁) :=
      mem_semimetricBall_iff.mp (semimetricInterior_subset c _ hg₁_int)
    have hz₂_dist : c z₂ g₂ < ε / (2 * C₁) :=
      mem_semimetricBall_iff.mp (semimetricInterior_subset c _ hg₂_int)
    let w₁ : List (Fin ℓ) := i :: (σ ++ v₀)
    let w₂ : List (Fin ℓ) := j :: (τ ++ v₀)
    let y₁ : X := wordMap f w₁ z₁
    let y₂ : X := wordMap f w₂ z₂
    have hyw : wordMap f w₁ g₁ = wordMap f w₂ g₂ := by
      dsimp [w₁, w₂]
      rw [wordMap_cons, wordMap_cons, Function.comp_apply, Function.comp_apply, hu₂_eq, hy_eq]
    have hcy₁ : c y₁ (wordMap f w₁ g₁) < wordProd r w₁ * (ε / (2 * C₁)) := by
      dsimp [y₁]; rw [wordMap_similitude hsim w₁ z₁ g₁]
      exact mul_lt_mul_of_pos_left hz₁_dist (wordProd_pos hsim.ratio_pos w₁)
    have hcy₂ : c y₂ (wordMap f w₁ g₁) < wordProd r w₂ * (ε / (2 * C₁)) := by
      dsimp [y₂]; rw [hyw, wordMap_similitude hsim w₂ z₂ g₂]
      exact mul_lt_mul_of_pos_left hz₂_dist (wordProd_pos hsim.ratio_pos w₂)
    let M : ℝ := max (wordProd r w₁) (wordProd r w₂)
    have hM_pos : 0 < M := lt_max_of_lt_left (wordProd_pos hsim.ratio_pos w₁)
    have hM_le_one : M ≤ 1 := max_le
      (wordProd_le_one (fun k ↦ (hsim.ratio_pos k).le) (fun k ↦ (hsim.ratio_lt_one k).le) w₁)
      (wordProd_le_one (fun k ↦ (hsim.ratio_pos k).le) (fun k ↦ (hsim.ratio_lt_one k).le) w₂)
    let t : ℝ := M * (ε / (2 * C₁))
    have ht_pos : 0 < t := mul_pos hM_pos (div_pos hε0 (by positivity))
    have ht_lt_R₀ : t < R₀ := by
      have h1 : t ≤ ε / (2 * C₁) :=
        mul_le_of_le_one_left (div_pos hε0 (by positivity)).le hM_le_one
      exact (h1.trans_lt hε_rad_lt).trans_le (min_le_left _ _)
    have hcy₁_le : c y₁ (wordMap f w₁ g₁) ≤ t :=
      hcy₁.le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_pos hε0 (by positivity)).le)
    have hcy₂_le : c (wordMap f w₁ g₁) y₂ ≤ t := by
      rw [hc_semi.comm]
      exact hcy₂.le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_pos hε0 (by positivity)).le)
    have hcy₁y₂ : c y₁ y₂ < ε * M := by
      have hmod_le := (ofReal_le_semimetricTriangleModulus hcy₁_le hcy₂_le).trans
        (hmod t ht_pos ht_lt_R₀)
      have hreal_le : c y₁ y₂ ≤ C₀ * t :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmod_le
      have hC₁_le : C₀ * t ≤ C₁ * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht_pos.le
      have hcalc : C₁ * t = (ε / 2) * M := by
        dsimp [t]; field_simp [show C₁ ≠ 0 by linarith]
      have hlt : (ε / 2) * M < ε * M := mul_lt_mul_of_pos_right (half_lt_self hε0) hM_pos
      linarith
    rcases le_total (wordProd r w₁) (wordProd r w₂) with hcmp | hcmp
    · have hM_eq : M = wordProd r w₂ := max_eq_right hcmp
      have hsep₂ := semimetricSetDist_wordMap_attractor_ge_of_max hc hnorm hsim hK hdiam_pos hε0
        hv₀_ne hv₀_max hij.symm τ
      have hy₁_in : y₁ ∈ f i '' (K : Set X) := by
        have h1 : wordMap f w₁ '' (K : Set X) ⊆ f i '' (K : Set X) := by
          dsimp [w₁]; rw [wordMap_cons, image_comp]
          exact image_mono (wordMap_image_subset_attractor hK (σ ++ v₀))
        exact h1 (mem_image_of_mem _ hz₁K)
      have hy₂_in : y₂ ∈ wordMap f w₂ '' (K : Set X) := mem_image_of_mem _ hz₂K
      have hdist_le := (hsep₂.trans (semimetricSetDist_le_of_mem hy₁_in hy₂_in))
      have hreal : ε * wordProd r w₂ ≤ c y₁ y₂ :=
        (ENNReal.ofReal_le_ofReal_iff (hc_semi.nonneg y₁ y₂)).mp hdist_le
      rw [hM_eq] at hcy₁y₂; linarith
    · have hM_eq : M = wordProd r w₁ := max_eq_left hcmp
      have hsep₁ := semimetricSetDist_wordMap_attractor_ge_of_max hc hnorm hsim hK hdiam_pos hε0
        hv₀_ne hv₀_max hij σ
      have hy₂_in : y₂ ∈ f j '' (K : Set X) := by
        have h1 : wordMap f w₂ '' (K : Set X) ⊆ f j '' (K : Set X) := by
          dsimp [w₂]; rw [wordMap_cons, image_comp]
          exact image_mono (wordMap_image_subset_attractor hK (τ ++ v₀))
        exact h1 (mem_image_of_mem _ hz₂K)
      have hy₁_in : y₁ ∈ wordMap f w₁ '' (K : Set X) := mem_image_of_mem _ hz₁K
      have hdist_le := hsep₁.trans (semimetricSetDist_le_of_mem hy₂_in hy₁_in)
      have hreal : ε * wordProd r w₁ ≤ c y₂ y₁ :=
        (ENNReal.ofReal_le_ofReal_iff (hc_semi.nonneg y₂ y₁)).mp hdist_le
      rw [hc_semi.comm] at hreal
      rw [hM_eq] at hcy₁y₂; linarith

/-- Equivalence between the open set condition and positivity of the $\alpha$-dimensional
semimetric Hausdorff measure $\mathcal{H}^\alpha(K) > 0$ at the similarity dimension $\alpha$,
combining the forward Moran--Hutchinson theorem and Theorem 5.1. -/
theorem openSetCondition_iff_semimetricHausdorffMeasure_pos {c : X → X → ℝ}
    (hstrong : IsStronglyRegularSemimetric c) (hnorm : IsNormalSemimetric c)
    (hcomp : IsSemimetricComplete c) (hdoub : IsSemimetricDoubling c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X)) {α : ℝ} (hα_pos : 0 < α)
    (hα_sum : ∑ j : Fin ℓ, r j ^ α = 1) :
    OpenSetCondition c f ↔ 0 < semimetricHausdorffMeasure c α (K : Set X) :=
  ⟨fun hosc ↦ semimetricHausdorffMeasure_attractor_pos hstrong hnorm hdoub hosc hsim hK hα_pos
      hα_sum,
    fun hH_pos ↦ openSetCondition_of_semimetricHausdorffMeasure_pos hstrong hnorm hcomp hdoub
      hsim hK hα_pos hα_sum hH_pos⟩

end SeparationAndOpenSetNecessity

end Papers.arxiv_2608_16817
