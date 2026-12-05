module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei
   Yan, "The sharp threshold for rainbow stackings of random edge‐colourings", arXiv:2606.31376,
   https://arxiv.org/abs/2606.31376v1, DOI: https://doi.org/10.1112/blms.70522. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.FixedPairs
public import Papers.arxiv_2606_31376.Defs

/-!
# Second-Moment Symmetry Reduction and Pairwise/Total Collision Weights

Shared second-moment foundations for Sections 3–5 of *The sharp threshold for rainbow stackings of
random edge-colourings* (`rainbow_stacking.tex`), connecting the
uniform random edge-colouring model in `Papers.arxiv_2606_31376.Defs` with the setwise-fixed pair
enumerations in `PaperLib.Combinatorics.Derangements.FixedPairs`:

- **Identity & relative stackings (`idStacking`, `relStacking`)**: vertex-relabelling invariance of
  joint rainbow indicators $\mathbb{E}[Z_\sigma Z_\tau] = \mathbb{E}[Z_{\mathrm{id}} Z_\pi]$ and the
  second-moment expansion $\mathbb{E}[Z^2] = (n!)^m \sum_{\pi \in \mathfrak{S}_n^m}
  \mathbb{E}[Z_{\mathrm{id}} Z_\pi]$.
- **Relative permutations & collision weights (`relPerm`, `pairWeight`, `layerEdgeWeight`,
  `totalWeight`)**: pairwise overlap $\mathrm{wt}_{k\ell}(\pi) = \binom{f_{k\ell}(\pi)}{2} +
  t_{k\ell}(\pi)$, complete-graph edge-collision characterization $|\{e \in \binom{[n]}{2} \mid
  \pi_k(e) = \pi_\ell(e)\}|$, symmetric layer-graph weight lifting on `Sym2 (Fin m)`, and total
  collision weight $\mathrm{wt}(\pi) = \sum_{1 \le k < \ell \le m} \mathrm{wt}_{k\ell}(\pi)$.

## Main declarations

- `idStacking`, `relStacking`, `relabelColoring`,
  `integral_rainbowStackingIndicator_mul`,
  `integral_rainbowStackingCount_sq`.
- `relPerm`, `pairWeight`,
  `pairWeight_eq_choose_add_twoCycleCount`,
  `pairWeight_eq_card_filter_completeEdge`, `layerEdgeWeight`,
  `totalWeight`, `totalWeight_eq_sum_lt`,
  `two_mul_totalWeight`, `totalWeight_le`.

## Source correspondence

- Section 3 (`\label{sec:second_moment}`, lines 276–310):
  - `\label{eq:second_moment_reduction}`: `integral_rainbowStackingIndicator_mul`,
    `integral_rainbowStackingCount_sq`.
  - `\label{eq:weight_def}` and Section 5.1 `\label{eq:q-ft-detailed}`: `relPerm`, `pairWeight`,
    `pairWeight_eq_choose_add_twoCycleCount`, `pairWeight_eq_card_filter_completeEdge`,
    `layerEdgeWeight`, `totalWeight`, `totalWeight_eq_sum_lt`, `two_mul_totalWeight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_31376

/-! ### 1. Identity Stacking, Relative Stackings, and Second-Moment Reduction -/

section SecondMomentReduction

/-- The identity stacking $\mathrm{id} = (1, \dots, 1) \in \mathfrak{S}_n^m$. -/
def idStacking (m n : ℕ) : Fin m → Equiv.Perm (Fin n) :=
  fun _ ↦ 1

theorem idStacking_def (m n : ℕ) : idStacking m n = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem idStacking_apply (m n : ℕ) (i : Fin m) : idStacking m n i = 1 := rfl

/-- Relative stacking $\pi = (\sigma_1 \tau_1^{-1}, \dots, \sigma_m \tau_m^{-1})$ associated to two
stackings $\sigma, \tau \in \mathfrak{S}_n^m$. -/
def relStacking {m n : ℕ} (σ τ : Fin m → Equiv.Perm (Fin n)) : Fin m → Equiv.Perm (Fin n) :=
  fun i ↦ σ i * (τ i)⁻¹

theorem relStacking_def {m n : ℕ} (σ τ : Fin m → Equiv.Perm (Fin n)) :
    relStacking σ τ = fun i ↦ σ i * (τ i)⁻¹ := rfl

@[simp, grind =]
theorem relStacking_apply {m n : ℕ} (σ τ : Fin m → Equiv.Perm (Fin n)) (i : Fin m) :
    relStacking σ τ i = σ i * (τ i)⁻¹ := rfl

@[simp]
theorem relStacking_idStacking_right {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    relStacking σ (idStacking m n) = σ := by
  ext i; simp

@[simp]
theorem relStacking_self {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    relStacking σ σ = idStacking m n := by
  ext i; simp

/-- Layerwise edge-relabelling bijection on $r$-edge-colouring tuples induced by a stacking
$\tau \in \mathfrak{S}_n^m$, sending $\chi$ to $(i, e) \mapsto \chi_i(\tau_i^{-1}(e))$. -/
def relabelColoring {m n r : ℕ} (τ : Fin m → Equiv.Perm (Fin n)) :
    (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) ≃
      (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) where
  toFun χ i e := χ i (permCompleteEdge (τ i)⁻¹ e)
  invFun χ i e := χ i (permCompleteEdge (τ i) e)
  left_inv χ := by ext i e; simp
  right_inv χ := by ext i e; simp

@[simp, grind =]
theorem relabelColoring_apply {m n r : ℕ} (τ : Fin m → Equiv.Perm (Fin n))
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) (i : Fin m)
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    relabelColoring τ χ i e = χ i (permCompleteEdge (τ i)⁻¹ e) := rfl

@[simp]
theorem isRainbowStacking_relabelColoring_idStacking {m n r : ℕ}
    (τ : Fin m → Equiv.Perm (Fin n))
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) :
    IsRainbowStacking (relabelColoring τ χ) (idStacking m n) ↔ IsRainbowStacking χ τ := by
  simp [isRainbowStacking_iff]

@[simp]
theorem isRainbowStacking_relabelColoring_relStacking {m n r : ℕ}
    (σ τ : Fin m → Equiv.Perm (Fin n))
    (χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) :
    IsRainbowStacking (relabelColoring τ χ) (relStacking σ τ) ↔ IsRainbowStacking χ σ := by
  simp only [isRainbowStacking_iff, relabelColoring_apply, relStacking_apply, mul_inv_rev, inv_inv,
    ← permCompleteEdge_mul, inv_mul_cancel_left]

/-- Joint expectation invariance $\mathbb{E}[Z_\sigma Z_\tau] =
\mathbb{E}[Z_{\mathrm{id}} Z_{\sigma \tau^{-1}}]$ under `uniformEdgeColoringMeasure m n r`. -/
theorem integral_rainbowStackingIndicator_mul {m n r : ℕ} [NeZero r]
    (σ τ : Fin m → Equiv.Perm (Fin n)) :
    ∫ χ, (rainbowStackingIndicator χ σ : ℝ) * (rainbowStackingIndicator χ τ : ℝ)
        ∂uniformEdgeColoringMeasure m n r =
      ∫ χ, (rainbowStackingIndicator χ (idStacking m n) : ℝ) *
        (rainbowStackingIndicator χ (relStacking σ τ) : ℝ)
        ∂uniformEdgeColoringMeasure m n r := by
  rw [integral_uniformEdgeColoringMeasure_eq_sum, integral_uniformEdgeColoringMeasure_eq_sum]
  congr 1
  symm
  rw [← Equiv.sum_comp (relabelColoring τ)]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  by_cases hσ : IsRainbowStacking χ σ <;> by_cases hτ : IsRainbowStacking χ τ <;>
    simp [rainbowStackingIndicator_def, hσ, hτ]

/-- Second-moment symmetry reduction
$\mathbb{E}[Z^2] = (n!)^m \sum_{\pi \in \mathfrak{S}_n^m} \mathbb{E}[Z_{\mathrm{id}} Z_\pi]$. -/
theorem integral_rainbowStackingCount_sq (m n r : ℕ) [NeZero r] :
    ∫ χ, ((rainbowStackingCount χ : ℝ) ^ 2) ∂uniformEdgeColoringMeasure m n r =
      (n.factorial : ℝ) ^ m *
        ∑ π : Fin m → Equiv.Perm (Fin n),
          ∫ χ, (rainbowStackingIndicator χ (idStacking m n) : ℝ) *
            (rainbowStackingIndicator χ π : ℝ) ∂uniformEdgeColoringMeasure m n r := by
  rw [integral_uniformEdgeColoringMeasure_eq_sum]
  have hexp :
      (∑ χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r,
        ((rainbowStackingCount χ : ℝ) ^ 2)) =
      ∑ p : (Fin m → Equiv.Perm (Fin n)) × (Fin m → Equiv.Perm (Fin n)),
        ∑ χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r,
          (rainbowStackingIndicator χ p.1 : ℝ) * (rainbowStackingIndicator χ p.2 : ℝ) := by
    have hsq : ∀ χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r,
        ((rainbowStackingCount χ : ℝ) ^ 2) =
          ∑ p : (Fin m → Equiv.Perm (Fin n)) × (Fin m → Equiv.Perm (Fin n)),
            (rainbowStackingIndicator χ p.1 : ℝ) * (rainbowStackingIndicator χ p.2 : ℝ) := by
      intro χ
      rw [sq, rainbowStackingCount_def, Nat.cast_sum, Finset.sum_mul_sum,
        ← Finset.univ_product_univ, Finset.sum_product]
    simp_rw [hsq]
    exact Finset.sum_comm
  rw [hexp, Finset.sum_div]
  simp_rw [← integral_uniformEdgeColoringMeasure_eq_sum]
  rw [Finset.sum_congr rfl fun p _ ↦ integral_rainbowStackingIndicator_mul p.1 p.2]
  let eProd : ((Fin m → Equiv.Perm (Fin n)) × (Fin m → Equiv.Perm (Fin n))) ≃
      ((Fin m → Equiv.Perm (Fin n)) × (Fin m → Equiv.Perm (Fin n))) :=
    { toFun := fun p ↦ (fun i ↦ p.1 i * p.2 i, p.2)
      invFun := fun p ↦ (relStacking p.1 p.2, p.2)
      left_inv := fun p ↦ by ext i <;> simp
      right_inv := fun p ↦ by ext i <;> simp }
  rw [← Equiv.sum_comp eProd, Fintype.sum_prod_type]
  have hrel : ∀ π τ : Fin m → Equiv.Perm (Fin n),
      relStacking (eProd (π, τ)).1 (eProd (π, τ)).2 = π := fun π τ ↦ by
    ext i; simp [eProd]
  simp_rw [hrel, Finset.sum_const, Finset.card_univ, card_stacking, nsmul_eq_mul, Nat.cast_pow,
    ← Finset.mul_sum]

end SecondMomentReduction

/-! ### 2. Relative Permutations, Pairwise Collision Weights, and Total Collision Weight -/

section CollisionWeights

/-- Relative vertex permutation $\tau_{k\ell} = \pi_k^{-1} \pi_\ell \in \mathfrak{S}_n$ between
layers $k$ and $\ell$. -/
def relPerm {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) (k l : Fin m) : Equiv.Perm (Fin n) :=
  (π k)⁻¹ * π l

theorem relPerm_def {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) (k l : Fin m) :
    relPerm π k l = (π k)⁻¹ * π l := rfl

@[simp, grind =]
theorem relPerm_self {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) (k : Fin m) :
    relPerm π k k = 1 :=
  inv_mul_cancel (π k)

theorem relPerm_inv {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) (k l : Fin m) :
    (relPerm π k l)⁻¹ = relPerm π l k := by
  simp [relPerm_def, mul_inv_rev]

theorem relPerm_mul_relPerm {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) (k j l : Fin m) :
    relPerm π k j * relPerm π j l = relPerm π k l := by
  simp [relPerm_def, mul_assoc]

@[simp, grind =]
theorem relPerm_idStacking {m n : ℕ} (k l : Fin m) :
    relPerm (idStacking m n) k l = 1 := by
  simp [relPerm_def]

/-- Pairwise collision weight $\mathrm{wt}_{k\ell}(\pi) := q(\pi_k^{-1} \pi_\ell)$, the number of
unordered distinct vertex pairs of $[n]$ fixed setwise by $\tau_{k\ell} = \pi_k^{-1} \pi_\ell$. -/
def pairWeight {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) (k l : Fin m) : ℕ :=
  (relPerm π k l).fixedPairCount

theorem pairWeight_def {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) (k l : Fin m) :
    pairWeight π k l = (relPerm π k l).fixedPairCount := rfl

@[simp, grind =]
theorem pairWeight_self {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) (k : Fin m) :
    pairWeight π k k = edgeCount n := by
  simp [pairWeight_def, edgeCount_def]

theorem pairWeight_comm {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) (k l : Fin m) :
    pairWeight π k l = pairWeight π l k := by
  rw [pairWeight_def, pairWeight_def, ← relPerm_inv, Equiv.Perm.fixedPairCount_inv]

theorem pairWeight_le_edgeCount {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) (k l : Fin m) :
    pairWeight π k l ≤ edgeCount n := by
  simpa [pairWeight_def, edgeCount_def] using (relPerm π k l).fixedPairCount_le_choose_two

/-- Decomposition $\mathrm{wt}_{k\ell}(\pi) = \binom{f_{k\ell}(\pi)}{2} + t_{k\ell}(\pi)$ into fixed
points and $2$-cycles of $\tau_{k\ell} = \pi_k^{-1} \pi_\ell$. -/
theorem pairWeight_eq_choose_add_twoCycleCount {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    (k l : Fin m) :
    pairWeight π k l =
      (relPerm π k l).fixedPointCount.choose 2 + (relPerm π k l).unorderedTwoCycleCount :=
  (relPerm π k l).fixedPairCount_eq_choose_add_unorderedTwoCycleCount

/-- `pairWeight π k l` counts edges $e \in \binom{[n]}{2}$ mapped to the same edge by $\pi_k$ and
$\pi_\ell$. -/
theorem pairWeight_eq_card_filter_completeEdge {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n))
    (k l : Fin m) :
    pairWeight π k l =
      (Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
        permCompleteEdge (π k) e = permCompleteEdge (π l) e).card := by
  rw [pairWeight_def, Equiv.Perm.fixedPairCount_def,
    Equiv.Perm.fixedPairFinset_eq_filter_edgeFinset_top]
  let emb : (⊤ : SimpleGraph (Fin n)).edgeSet ↪ Sym2 (Fin n) := ⟨Subtype.val, Subtype.val_injective⟩
  have himg : (Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
      permCompleteEdge (π k) e = permCompleteEdge (π l) e).map emb =
      (⊤ : SimpleGraph (Fin n)).edgeFinset.filter
        (fun e ↦ e.map (relPerm π k l) = e) := by
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨⟨e, he⟩, hEq, rfl⟩
      refine ⟨he, ?_⟩
      have h1 : permCompleteEdge (relPerm π k l) ⟨e, he⟩ = ⟨e, he⟩ := by
        rw [relPerm_def, permCompleteEdge_mul, permCompleteEdge_eq_iff_eq_inv, inv_inv, hEq]
      simpa [val_permCompleteEdge] using congrArg Subtype.val h1
    · rintro ⟨hs, hmap⟩
      refine ⟨⟨s, hs⟩, ?_, rfl⟩
      have h1 : permCompleteEdge (relPerm π k l) ⟨s, hs⟩ = ⟨s, hs⟩ := by
        apply Subtype.ext
        simpa [val_permCompleteEdge] using hmap
      rw [relPerm_def, permCompleteEdge_mul, permCompleteEdge_eq_iff_eq_inv, inv_inv] at h1
      exact h1.symm
  rw [← Finset.card_map emb, himg]

@[simp, grind =]
theorem pairWeight_idStacking {m n : ℕ} (k l : Fin m) :
    pairWeight (idStacking m n) k l = edgeCount n := by
  simp [pairWeight_def, edgeCount_def]

/-- Symmetric edge weight on `Sym2 (Fin m)` lifting `pairWeight π` to unordered layer pairs. -/
def layerEdgeWeight {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) : Sym2 (Fin m) → ℕ :=
  Sym2.lift ⟨pairWeight π, pairWeight_comm π⟩

theorem layerEdgeWeight_def {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    layerEdgeWeight π = Sym2.lift ⟨pairWeight π, pairWeight_comm π⟩ := rfl

@[simp, grind =]
theorem layerEdgeWeight_mk {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) (k l : Fin m) :
    layerEdgeWeight π s(k, l) = pairWeight π k l := rfl

/-- Total collision weight $\mathrm{wt}(\pi) = \sum_{\{k, \ell\} \in \binom{[m]}{2}}
\mathrm{wt}_{k\ell}(\pi)$ summed over the edges of the complete layer graph $K_m$. -/
def totalWeight {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) : ℕ :=
  ∑ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset, layerEdgeWeight π e

theorem totalWeight_def {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    totalWeight π = ∑ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset, layerEdgeWeight π e := rfl

private lemma card_edgeFinset_top_fin (m : ℕ) :
    (⊤ : SimpleGraph (Fin m)).edgeFinset.card = m.choose 2 := by
  exact (Fintype.card_of_subtype (⊤ : SimpleGraph (Fin m)).edgeFinset
    (fun _ ↦ SimpleGraph.mem_edgeFinset)).symm.trans (card_completeEdge m)

/-- Ordered double-counting identity $2\,\mathrm{wt}(\pi) = \sum_{k \ne \ell}
\mathrm{wt}_{k\ell}(\pi)$. -/
theorem two_mul_totalWeight {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    2 * totalWeight π =
      ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k, pairWeight π k l := by
  have hoff :
      (∑ k : Fin m, ∑ l ∈ Finset.univ.erase k, pairWeight π k l) =
        ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, pairWeight π p.1 p.2 := by
    have h1 : ∀ k : Fin m,
        ∑ l ∈ Finset.univ.erase k, pairWeight π k l =
          ∑ l : Fin m, if k ≠ l then pairWeight π k l else 0 := by
      intro k
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext l; simp [ne_comm]
    simp_rw [h1]
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨k, l⟩; simp [Finset.mem_offDiag]
  rw [hoff, totalWeight_def]
  have hmap :
      ∀ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
        ((Finset.univ : Finset (Fin m)).offDiag.filter (fun p ↦ s(p.1, p.2) = e)).card = 2 := by
    intro e he
    rcases e with ⟨k, l⟩
    have hne : k ≠ l := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hset :
        ((Finset.univ : Finset (Fin m)).offDiag.filter (fun p ↦ s(p.1, p.2) = s(k, l))) =
          {(k, l), (l, k)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, Sym2.eq,
        Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hne, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair (by intro h; exact hne (Prod.mk.inj h).1)]
  calc
    2 * ∑ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset, layerEdgeWeight π e
      = ∑ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset, 2 * layerEdgeWeight π e := Finset.mul_sum ..
    _ = ∑ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
          ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag.filter (fun p ↦ s(p.1, p.2) = e),
            pairWeight π p.1 p.2 := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hconst :
            ∀ p ∈ (Finset.univ : Finset (Fin m)).offDiag.filter (fun p ↦ s(p.1, p.2) = e),
              pairWeight π p.1 p.2 = layerEdgeWeight π e := by
          intro p hp
          have hpe : s(p.1, p.2) = e := (Finset.mem_filter.mp hp).2
          rw [← hpe, layerEdgeWeight_mk]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hmap e he, smul_eq_mul]
    _ = ∑ p ∈ (Finset.univ : Finset (Fin m)).offDiag, pairWeight π p.1 p.2 := by
        exact Finset.sum_fiberwise_of_maps_to
          (g := fun p : Fin m × Fin m ↦ s(p.1, p.2))
          (fun p hp ↦ by
            obtain ⟨_, _, hne⟩ := Finset.mem_offDiag.mp hp
            simpa [SimpleGraph.mem_edgeFinset] using hne) _

/-- Upper-triangular formula $\mathrm{wt}(\pi) = \sum_{1 \le k < \ell \le m}
\mathrm{wt}_{k\ell}(\pi)$. -/
theorem totalWeight_eq_sum_lt {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    totalWeight π =
      ∑ k : Fin m, ∑ l ∈ Finset.univ.filter (k < ·), pairWeight π k l := by
  have h2 :
      2 * (∑ k : Fin m, ∑ l ∈ Finset.univ.filter (k < ·), pairWeight π k l) =
        ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k, pairWeight π k l := by
    have hsplit : ∀ k : Fin m,
        ∑ l ∈ Finset.univ.erase k, pairWeight π k l =
          (∑ l ∈ Finset.univ.filter (k < ·), pairWeight π k l) +
            (∑ l ∈ Finset.univ.filter (· < k), pairWeight π k l) := by
      intro k
      have hunion :
          Finset.univ.erase k =
            Finset.univ.filter (k < ·) ∪ Finset.univ.filter (· < k) := by
        ext l
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        omega
      have hdisj :
          Disjoint (Finset.univ.filter (k < ·)) (Finset.univ.filter (· < k)) :=
        Finset.disjoint_filter.mpr fun l _ h1 h2 ↦ lt_asymm h1 h2
      rw [hunion, Finset.sum_union hdisj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap :
        (∑ k : Fin m, ∑ l ∈ Finset.univ.filter (· < k), pairWeight π k l) =
          ∑ l : Fin m, ∑ k ∈ Finset.univ.filter (l < ·), pairWeight π l k := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      if hlk : l < k then simp [hlk, pairWeight_comm π k l] else simp [hlk]
    rw [hswap, two_mul]
  linarith [two_mul_totalWeight π]

@[simp, grind =]
theorem totalWeight_idStacking (m n : ℕ) :
    totalWeight (idStacking m n) = m.choose 2 * edgeCount n := by
  have hconst : ∀ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
      layerEdgeWeight (idStacking m n) e = edgeCount n := by
    intro e _; rcases e with ⟨k, l⟩
    exact (layerEdgeWeight_mk (idStacking m n) k l).trans (pairWeight_idStacking k l)
  rw [totalWeight_def, Finset.sum_congr rfl hconst, Finset.sum_const, card_edgeFinset_top_fin,
    smul_eq_mul]

theorem totalWeight_le {m n : ℕ} (π : Fin m → Equiv.Perm (Fin n)) :
    totalWeight π ≤ m.choose 2 * edgeCount n := by
  calc
    totalWeight π = ∑ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset, layerEdgeWeight π e := rfl
    _ ≤ ∑ _e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset, edgeCount n := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rcases e with ⟨k, l⟩
      exact pairWeight_le_edgeCount π k l
    _ = m.choose 2 * edgeCount n := by
      rw [Finset.sum_const, card_edgeFinset_top_fin, smul_eq_mul]

end CollisionWeights

end Papers.arxiv_2606_31376
