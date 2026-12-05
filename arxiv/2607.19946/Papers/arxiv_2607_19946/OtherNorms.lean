module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Didin, Vsevolod Voronov, "The
   chromatic number of Euclidean space with dense color classes", arXiv:2607.19946,
   https://arxiv.org/abs/2607.19946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19946.LpBasics
public import Papers.arxiv_2607_19946.LpDensity
public import Papers.arxiv_2607_19946.LpOneFreeness
public import Papers.arxiv_2607_19946.LpRatFreeness

/-!
# Other Norms: `ℓ_∞`, Rational `ℓ_p`, and the Typical-Norm Conjecture

This module formalizes Section 4 (*"Other norms"*, `main.tex:419-511`) of Didin and Voronov (2026),
*"The chromatic number of Euclidean space with dense color classes"* (`arXiv:2607.19946`):

1. **Claim 5 (`main.tex:439-478`, `ℓ_∞`-norm)**:
   `χ_ed(ℝ^n; ‖·‖_∞) = χ(ℝ^n; ‖·‖_∞) = 2^n`, established on `Fin n → ℝ`,
   `PiLp ⊤ (fun _ : Fin n ↦ ℝ)`, and `MinkowskiSpace (supMinkowskiNorm n)` via the `n`-fold
   product of `realDenseTwoColoring` and the `{0, 1}^n` unit-distance clique.
2. **Claim 6 (`main.tex:480-493`, rational `ℓ_p`-norm)**:
   for every rational `q ≥ 1`,
   `denseUnitChromaticNumber (PiLp (ENNReal.ofReal q) (Fin n → ℝ)) ≤ n * χ(...) + 1`, proved via
   `dense_sphereFamilyInterLp` (`LpDensity`) and `unitDistFreeLp_sphereTupleInter_{one,gt_one}`
   (`LpOneFreeness`, `LpRatFreeness`).
3. **Conjecture (`main.tex:502-511`)**: bridges `SimpleGraph.TypicalNormDenseChromaticConjectureAt`
   and `SimpleGraph.TypicalNormDenseChromaticConjecture` (canonical PaperLib predicates) with the
   unconditional base cases `n = 0` and `n = 1`.

## Main declarations

- `Papers.arxiv_2607_19946.supProductTwoColoring`,
  `Papers.arxiv_2607_19946.denseUnitChromaticNumber_pi_eq`,
  `Papers.arxiv_2607_19946.chromaticNumber_unitDistGraph_pi_eq`,
  `Papers.arxiv_2607_19946.denseUnitChromaticNumber_piLp_top_eq`,
  `Papers.arxiv_2607_19946.chromaticNumber_unitDistGraph_piLp_top_eq`,
  `Papers.arxiv_2607_19946.denseUnitChromaticNumber_supMinkowskiSpace_eq`,
  `Papers.arxiv_2607_19946.chromaticNumber_unitDistGraph_supMinkowskiSpace_eq`
- `Papers.arxiv_2607_19946.denseUnitChromaticNumber_piLp_rat_le_mul_add_one_of_coloring`,
  `Papers.arxiv_2607_19946.denseUnitChromaticNumber_piLp_rat_le_mul_add_one`,
  `Papers.arxiv_2607_19946.denseUnitChromaticNumber_piLp_rat_le_nat_mul_chromaticNumber_add_one`
- `Papers.arxiv_2607_19946.typicalNormDenseChromaticConjectureAt_dim_zero`,
  `Papers.arxiv_2607_19946.typicalNormDenseChromaticConjectureAt_dim_one`,
  `Papers.arxiv_2607_19946.typicalNormDenseChromaticConjecture_dim_spec`

## Source correspondence

- `main.tex:439-478` (Claim 5): `supProductTwoColoring`, `denseUnitChromaticNumber_pi_eq`,
  `chromaticNumber_unitDistGraph_pi_eq`, `denseUnitChromaticNumber_piLp_top_eq`,
  `chromaticNumber_unitDistGraph_piLp_top_eq`, `denseUnitChromaticNumber_supMinkowskiSpace_eq`,
  `chromaticNumber_unitDistGraph_supMinkowskiSpace_eq`.
- `main.tex:480-493` (Claim 6): `denseUnitChromaticNumber_piLp_rat_le_mul_add_one_of_coloring`,
  `denseUnitChromaticNumber_piLp_rat_le_mul_add_one`,
  `denseUnitChromaticNumber_piLp_rat_le_nat_mul_chromaticNumber_add_one`.
- `main.tex:502-511` (Conjecture): `typicalNormDenseChromaticConjectureAt_dim_zero`,
  `typicalNormDenseChromaticConjectureAt_dim_one`,
  `typicalNormDenseChromaticConjecture_dim_spec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19946

open SimpleGraph
open scoped ENNReal

/-! ### 1. Claim 5: Exact `2^n` Bound in `(ℝ^n; ‖·‖_∞)` -/

section SupNormBounds

/-- The product coloring of `Fin n → ℝ` with `Fin n → Fin 2` obtained by applying
`SimpleGraph.realDenseTwoColoring` coordinatewise. -/
noncomputable def supProductTwoColoring (n : ℕ) (x : Fin n → ℝ) : Fin n → Fin 2 :=
  fun i ↦ realDenseTwoColoring (x i)

/-- Definitional expansion of `supProductTwoColoring`. -/
theorem supProductTwoColoring_def (n : ℕ) (x : Fin n → ℝ) :
    supProductTwoColoring n x = fun i ↦ realDenseTwoColoring (x i) := rfl

/-- `supProductTwoColoring n` is a proper unit-distance coloring of `Fin n → ℝ` (`‖·‖_∞`). -/
theorem isProperUnitColoring_supProductTwoColoring (n : ℕ) :
    IsProperUnitColoring (supProductTwoColoring n) := by
  intro x y hd heq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : x = y := Subsingleton.elim x y
    simp at hd
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [dist_eq_norm, Pi.norm_def] at hd
  obtain ⟨i₀, _, hi₀⟩ := (Finset.univ : Finset (Fin n)).exists_mem_eq_sup
    Finset.univ_nonempty (fun i ↦ ‖x i - y i‖₊)
  have hd_i₀ : Dist.dist (x i₀) (y i₀) = 1 := by
    rw [dist_eq_norm]
    exact (congrArg (fun r : NNReal ↦ (r : ℝ)) hi₀.symm).trans (by simpa [Pi.sub_apply] using hd)
  have hne := isProperUnitColoring_realDenseTwoColoring hd_i₀
  exact hne (congrFun heq i₀)

/-- Every color class of `supProductTwoColoring n` is everywhere dense in `Fin n → ℝ`. -/
theorem isEverywhereDenseColoring_supProductTwoColoring (n : ℕ) :
    IsEverywhereDenseColoring (supProductTwoColoring n) :=
  IsEverywhereDenseColoring.pi (fun _ : Fin n ↦ isEverywhereDenseColoring_realDenseTwoColoring)

/-- Upper bound `denseUnitChromaticNumber (Fin n → ℝ) ≤ (2 : ℕ∞) ^ n`. -/
theorem denseUnitChromaticNumber_pi_le_two_pow (n : ℕ) :
    denseUnitChromaticNumber (Fin n → ℝ) ≤ (2 : ℕ∞) ^ n := by
  classical
  let e : (Fin n → Fin 2) ≃ Fin (2 ^ n) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_fin])
  have hp : IsProperUnitColoring (e ∘ supProductTwoColoring n) :=
    (isProperUnitColoring_supProductTwoColoring n).comp_equiv e
  have hd : IsEverywhereDenseColoring (e ∘ supProductTwoColoring n) :=
    (isEverywhereDenseColoring_supProductTwoColoring n).comp_equiv e
  have hle : denseUnitChromaticNumber (Fin n → ℝ) ≤ ((2 ^ n : ℕ) : ℕ∞) :=
    denseUnitChromaticNumber_le_of_coloring hp hd
  simpa using hle

/-- Lower bound `(2 : ℕ∞) ^ n ≤ (unitDistGraph (Fin n → ℝ)).chromaticNumber` from the unit cube
clique `{0, 1}^n`. -/
theorem two_pow_le_chromaticNumber_unitDistGraph_pi (n : ℕ) :
    (2 : ℕ∞) ^ n ≤ (unitDistGraph (Fin n → ℝ)).chromaticNumber := by
  let emb : (Fin n → Bool) → (Fin n → ℝ) := fun b i ↦ if b i then 1 else 0
  have hadj : ∀ ⦃u v : Fin n → Bool⦄, (⊤ : SimpleGraph (Fin n → Bool)).Adj u v →
      (unitDistGraph (Fin n → ℝ)).Adj (emb u) (emb v) := by
    intro u v huv
    rw [top_adj] at huv
    rw [unitDistGraph_adj, dist_eq_norm]
    have hdiff : ∃ i₀ : Fin n, u i₀ ≠ v i₀ := by
      by_contra h
      push Not at h
      exact huv (funext h)
    obtain ⟨i₀, hi₀⟩ := hdiff
    have : Nonempty (Fin n) := ⟨i₀⟩
    have hle : ‖emb u - emb v‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      dsimp only [emb]
      by_cases hu : u i <;> by_cases hv : v i <;> simp [hu, hv]
    have hge : 1 ≤ ‖emb u - emb v‖ := by
      have hcoord : ‖(emb u - emb v) i₀‖ = 1 := by
        dsimp only [emb]
        by_cases hu : u i₀ <;> by_cases hv : v i₀ <;> simp [hu, hv] at hi₀ ⊢
      exact hcoord ▸ norm_le_pi_norm (emb u - emb v) i₀
    exact le_antisymm hle hge
  let φ : (⊤ : SimpleGraph (Fin n → Bool)) →g unitDistGraph (Fin n → ℝ) :=
    ⟨emb, fun {u v} huv ↦ hadj huv⟩
  have hle := SimpleGraph.chromaticNumber_mono_of_hom φ
  rw [SimpleGraph.chromaticNumber_top, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  simpa using hle

/-- **Claim 5** (`main.tex:439-447`, `Fin n → ℝ`): `χ_ed(ℝ^n; ‖·‖_∞) = 2^n`. -/
theorem denseUnitChromaticNumber_pi_eq (n : ℕ) :
    denseUnitChromaticNumber (Fin n → ℝ) = (2 : ℕ∞) ^ n :=
  le_antisymm (denseUnitChromaticNumber_pi_le_two_pow n)
    ((two_pow_le_chromaticNumber_unitDistGraph_pi n).trans
      (chromaticNumber_unitDistGraph_le_denseUnitChromaticNumber (Fin n → ℝ)))

/-- **Claim 5** (`main.tex:439-447`, `Fin n → ℝ`): `χ(ℝ^n; ‖·‖_∞) = 2^n`. -/
theorem chromaticNumber_unitDistGraph_pi_eq (n : ℕ) :
    (unitDistGraph (Fin n → ℝ)).chromaticNumber = (2 : ℕ∞) ^ n :=
  le_antisymm
    ((chromaticNumber_unitDistGraph_le_denseUnitChromaticNumber (Fin n → ℝ)).trans
      (denseUnitChromaticNumber_pi_eq n).le)
    (two_pow_le_chromaticNumber_unitDistGraph_pi n)

/-- Canonical isometric equivalence `PiLp ⊤ (fun _ : Fin n ↦ ℝ) ≃ᵢ (Fin n → ℝ)`. -/
noncomputable def piLpTopIsometryEquiv (n : ℕ) :
    PiLp ⊤ (fun _ : Fin n ↦ ℝ) ≃ᵢ (Fin n → ℝ) where
  toFun := WithLp.ofLp
  invFun := WithLp.toLp ⊤
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun x y := by
    simp only [edist_dist, dist_eq_norm]
    congr 1
    simpa [WithLp.ofLp_sub] using PiLp.norm_ofLp (x - y)

/-- **Claim 5** (`main.tex:439-447`, `PiLp ⊤`):
`denseUnitChromaticNumber (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) = 2^n`. -/
theorem denseUnitChromaticNumber_piLp_top_eq (n : ℕ) :
    denseUnitChromaticNumber (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) = (2 : ℕ∞) ^ n :=
  ((piLpTopIsometryEquiv n).denseUnitChromaticNumber_eq).trans (denseUnitChromaticNumber_pi_eq n)

/-- **Claim 5** (`main.tex:439-447`, `PiLp ⊤`):
`(unitDistGraph (PiLp ⊤ (fun _ : Fin n ↦ ℝ))).chromaticNumber = 2^n`. -/
theorem chromaticNumber_unitDistGraph_piLp_top_eq (n : ℕ) :
    (unitDistGraph (PiLp ⊤ (fun _ : Fin n ↦ ℝ))).chromaticNumber = (2 : ℕ∞) ^ n := by
  let hiso : unitDistGraph (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) ≃g unitDistGraph (Fin n → ℝ) :=
    { toEquiv := (piLpTopIsometryEquiv n).toEquiv
      map_rel_iff' := fun {a b} ↦ by simp [(piLpTopIsometryEquiv n).dist_eq a b] }
  exact (chromaticNumber_congr hiso).trans (chromaticNumber_unitDistGraph_pi_eq n)

/-- **Claim 5** (`main.tex:439-447`, `MinkowskiSpace`):
`denseUnitChromaticNumber (MinkowskiSpace (supMinkowskiNorm n)) = 2^n`. -/
theorem denseUnitChromaticNumber_supMinkowskiSpace_eq (n : ℕ) :
    denseUnitChromaticNumber (MinkowskiSpace (supMinkowskiNorm n)) = (2 : ℕ∞) ^ n :=
  ((supMinkowskiSpaceIsometryEquiv n).denseUnitChromaticNumber_eq).trans
    (denseUnitChromaticNumber_pi_eq n)

/-- **Claim 5** (`main.tex:439-447`, `MinkowskiSpace`):
`(unitDistGraph (MinkowskiSpace (supMinkowskiNorm n))).chromaticNumber = 2^n`. -/
theorem chromaticNumber_unitDistGraph_supMinkowskiSpace_eq (n : ℕ) :
    (unitDistGraph (MinkowskiSpace (supMinkowskiNorm n))).chromaticNumber = (2 : ℕ∞) ^ n := by
  let hiso : unitDistGraph (MinkowskiSpace (supMinkowskiNorm n)) ≃g unitDistGraph (Fin n → ℝ) :=
    { toEquiv := (supMinkowskiSpaceIsometryEquiv n).toEquiv
      map_rel_iff' := fun {a b} ↦ by
        change Dist.dist ((supMinkowskiSpaceIsometryEquiv n) a)
            ((supMinkowskiSpaceIsometryEquiv n) b) = 1 ↔ Dist.dist a b = 1
        rw [(supMinkowskiSpaceIsometryEquiv n).dist_eq a b] }
  exact (chromaticNumber_congr hiso).trans (chromaticNumber_unitDistGraph_pi_eq n)

end SupNormBounds

/-! ### 2. Claim 6: Upper Bound `χ_ed(ℝ^n; ‖·‖_p) ≤ n χ(ℝ^n; ‖·‖_p) + 1` for `p ∈ ℚ` -/

section RationalLpBounds

private lemma unitDistFreeLp_sphereTupleInter {q : ℚ} (hq : 1 ≤ q) {n : ℕ}
    [Fact (1 ≤ ENNReal.ofReal (q : ℝ))]
    {X₀ : Set (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ))}
    (hXi : IndexedCoordsAlgIndep (WithLp.ofLp '' X₀)) :
    ∀ ⦃y₁ y₂ : PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)⦄,
      y₁ ∈ sphereTupleInterLp (ENNReal.ofReal (q : ℝ)) X₀ →
      y₂ ∈ sphereTupleInterLp (ENNReal.ofReal (q : ℝ)) X₀ → Dist.dist y₁ y₂ ≠ 1 := by
  rcases eq_or_lt_of_le hq with rfl | hgt
  · let e : PiLp (ENNReal.ofReal ((1 : ℚ) : ℝ)) (fun _ : Fin n ↦ ℝ) ≃ᵢ
        PiLp 1 (fun _ : Fin n ↦ ℝ) :=
      { toFun := fun v ↦ WithLp.toLp 1 (WithLp.ofLp v)
        invFun := fun v ↦ WithLp.toLp (ENNReal.ofReal ((1 : ℚ) : ℝ)) (WithLp.ofLp v)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        isometry_toFun := fun u v ↦ by
          simp only [edist_dist]
          congr 1
          have h1 : (0 : ℝ) < (ENNReal.ofReal ((1 : ℚ) : ℝ)).toReal := by norm_num
          have h2 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
          rw [PiLp.dist_eq_sum h1, PiLp.dist_eq_sum h2]
          simp }
    let X₀' : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) := e '' X₀
    have hXi' : IndexedCoordsAlgIndep (WithLp.ofLp '' X₀') := by
      have himg : WithLp.ofLp '' X₀' = WithLp.ofLp '' X₀ := by
        ext v
        simp only [X₀', Set.mem_image]
        constructor
        · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨z, hz, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨e z, ⟨z, hz, rfl⟩, rfl⟩
      rwa [himg]
    have hmem : ∀ {y : PiLp (ENNReal.ofReal ((1 : ℚ) : ℝ)) (fun _ : Fin n ↦ ℝ)},
        y ∈ sphereTupleInterLp (ENNReal.ofReal ((1 : ℚ) : ℝ)) X₀ →
        e y ∈ sphereTupleInterLp 1 X₀' := by
      intro y hy
      rw [mem_sphereTupleInterLp_iff] at hy ⊢
      rcases hy with ⟨x, hx_inj, hx_mem, hx_d⟩
      refine ⟨fun j ↦ e (x j), e.injective.comp hx_inj, fun j ↦ ⟨x j, hx_mem j, rfl⟩,
        fun j ↦ ?_⟩
      rw [e.dist_eq, hx_d j]
    intro y₁ y₂ hy₁ hy₂ hd
    have hne := unitDistFreeLp_sphereTupleInter_one hXi' (hmem hy₁) (hmem hy₂)
    exact hne (by simpa [e.dist_eq] using hd)
  · exact unitDistFreeLp_sphereTupleInter_gt_one hgt hXi

/-- Coloring version of Claim 6 (`main.tex:480-493`): if `q : ℚ` satisfies `1 ≤ q` and
`PiLp (ENNReal.ofReal q) (Fin n → ℝ)` admits a proper `Fin k`-coloring, then
`denseUnitChromaticNumber (PiLp (ENNReal.ofReal q) (Fin n → ℝ)) ≤ n * k + 1`. -/
theorem denseUnitChromaticNumber_piLp_rat_le_mul_add_one_of_coloring {q : ℚ} (hq : 1 ≤ q)
    {n k : ℕ} [Fact (1 ≤ ENNReal.ofReal (q : ℝ))]
    {c : PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ) → Fin k}
    (hc : IsProperUnitColoring c) :
    denseUnitChromaticNumber (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)) ≤
      n * k + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, zero_add,
      denseUnitChromaticNumber_of_subsingleton, le_refl]
  let p := ENNReal.ofReal (q : ℝ)
  obtain ⟨X₀, _, hX₀_dense, hX₀_indep⟩ := exists_countable_dense_piLp_algIndep p n
  obtain ⟨X, hX_sub, hX_dense, hX_disj⟩ :=
    exists_partition_dense_subsets (fun _ hUo hUne ↦ isOpen_infinite_piLp hn hUo hUne)
      hX₀_dense hn
  have hX_free : ∀ j : Fin n, ∀ ⦃x y : PiLp p (fun _ : Fin n ↦ ℝ)⦄,
      x ∈ X j → y ∈ X j → Dist.dist x y ≠ 1 := fun j _ _ hx hy ↦
    unitDistFreeLp_of_indexedCoordsAlgIndep hq hX₀_indep (hX_sub j hx) (hX_sub j hy)
  let A : Fin k → Set (PiLp p (fun _ : Fin n ↦ ℝ)) := fun i ↦ colorClass c i
  have hA_free : ∀ i : Fin k, ∀ ⦃x y : PiLp p (fun _ : Fin n ↦ ℝ)⦄,
      x ∈ A i → y ∈ A i → Dist.dist x y ≠ 1 := fun i _ _ hx hy hd ↦
    hc hd (hx.trans hy.symm)
  let B : Fin (n * k + 1) → Set (PiLp p (fun _ : Fin n ↦ ℝ)) :=
    Fin.lastCases (sphereFamilyInterLp p X) fun idx ↦
      let ji := finProdFinEquiv.symm idx
      shiftedLayer (A ji.2) (X ji.1)
  refine denseUnitChromaticNumber_piLp_le_of_dense_cover hn B ?_ ?_ ?_
  · ext y
    refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
    by_cases hy : ∀ j : Fin n, ∃ x ∈ X j, Dist.dist x y = 1
    · exact Set.mem_iUnion.mpr ⟨Fin.last (n * k), by simpa [B] using hy⟩
    · push Not at hy
      obtain ⟨j, hj⟩ := hy
      let idx : Fin (n * k) := finProdFinEquiv (j, c y)
      refine Set.mem_iUnion.mpr ⟨idx.castSucc, ?_⟩
      simp only [B, Fin.lastCases_castSucc, idx, Equiv.symm_apply_apply, mem_shiftedLayer_iff]
      exact Or.inr ⟨rfl, fun x hx hd ↦ hj x hx (by rwa [_root_.dist_comm])⟩
  · intro m
    refine Fin.lastCases ?_ (fun idx ↦ ?_) m
    · simpa [B] using dense_sphereFamilyInterLp (q := (q : ℝ)) (by exact_mod_cast hq) hn hX_dense
    · simpa [B] using dense_shiftedLayer _ (hX_dense (finProdFinEquiv.symm idx).1)
  · intro m
    refine Fin.lastCases ?_ (fun idx ↦ ?_) m
    · simp only [B, Fin.lastCases_last]
      exact fun _ _ hu hv ↦ unitDistFreeLp_sphereTupleInter hq hX₀_indep
        (sphereFamilyInterLp_subset_sphereTupleInterLp hX_sub hX_disj hu)
        (sphereFamilyInterLp_subset_sphereTupleInterLp hX_sub hX_disj hv)
    · simp only [B, Fin.lastCases_castSucc]
      exact fun _ _ hu hv ↦ unitDistFree_shiftedLayer
        (hA_free (finProdFinEquiv.symm idx).2) (hX_free (finProdFinEquiv.symm idx).1) hu hv

/-- Colorability version of Claim 6 (`main.tex:480-493`) for rational `q ≥ 1`. -/
theorem denseUnitChromaticNumber_piLp_rat_le_mul_add_one {q : ℚ} (hq : 1 ≤ q) {n k : ℕ}
    [Fact (1 ≤ ENNReal.ofReal (q : ℝ))]
    (hcol : (unitDistGraph (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ))).Colorable k) :
    denseUnitChromaticNumber (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)) ≤
      n * k + 1 := by
  obtain ⟨C⟩ := hcol
  exact denseUnitChromaticNumber_piLp_rat_le_mul_add_one_of_coloring hq C.isProperUnitColoring

/-- **Claim 6** (`main.tex:480-493`): for rational `q ≥ 1`,
`denseUnitChromaticNumber (PiLp (ENNReal.ofReal q) (Fin n → ℝ)) ≤ n * χ(ℝ^n; ‖·‖_q) + 1`. -/
theorem denseUnitChromaticNumber_piLp_rat_le_nat_mul_chromaticNumber_add_one {q : ℚ} (hq : 1 ≤ q)
    (n : ℕ) [Fact (1 ≤ ENNReal.ofReal (q : ℝ))] :
    denseUnitChromaticNumber (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)) ≤
      (n : ℕ∞) * (unitDistGraph
        (PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ))).chromaticNumber + 1 := by
  let E := PiLp (ENNReal.ofReal (q : ℝ)) (fun _ : Fin n ↦ ℝ)
  by_cases htop : (unitDistGraph E).chromaticNumber = ⊤
  · rw [htop]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, zero_mul, zero_add]
      exact (denseUnitChromaticNumber_of_subsingleton E).le
    · rw [ENat.mul_top (Nat.cast_ne_zero.mpr hn.ne')]
      exact le_top
  · obtain ⟨m, hm⟩ := SimpleGraph.chromaticNumber_ne_top_iff_exists.mp htop
    have hcol : (unitDistGraph E).Colorable (unitDistGraph E).chromaticNumber.toNat :=
      SimpleGraph.colorable_chromaticNumber hm
    have hle := denseUnitChromaticNumber_piLp_rat_le_mul_add_one hq hcol
    have hcoe : ((unitDistGraph E).chromaticNumber.toNat : ℕ∞) =
        (unitDistGraph E).chromaticNumber := ENat.natCast_toNat htop
    simpa [hcoe] using hle

end RationalLpBounds

/-! ### 3. Conjecture: Typical Minkowski Norms (`main.tex:502-511`) -/

section TypicalNormConjecture

/-- Unconditional dimension-`0` verification of `SimpleGraph.TypicalNormDenseChromaticConjectureAt`
(`main.tex:502-511`). -/
theorem typicalNormDenseChromaticConjectureAt_dim_zero :
    TypicalNormDenseChromaticConjectureAt 0 :=
  typicalNormDenseChromaticConjectureAt_zero

/-- Unconditional dimension-`1` verification of `SimpleGraph.TypicalNormDenseChromaticConjectureAt`
(`main.tex:502-511`). -/
theorem typicalNormDenseChromaticConjectureAt_dim_one :
    TypicalNormDenseChromaticConjectureAt 1 :=
  typicalNormDenseChromaticConjectureAt_one

/-- Assuming the canonical conjecture `SimpleGraph.TypicalNormDenseChromaticConjecture`, for every
dimension `n`, the set of Minkowski norms `N : MinkowskiNorm n` with
`denseUnitChromaticNumber (MinkowskiSpace N) = 2^n` and
`(unitDistGraph (MinkowskiSpace N)).chromaticNumber = 2^n` is residual (comeagre). -/
theorem typicalNormDenseChromaticConjecture_dim_spec (hconj : TypicalNormDenseChromaticConjecture)
    (n : ℕ) :
    ∀ᶠ N : MinkowskiNorm n in residual (MinkowskiNorm n),
      denseUnitChromaticNumber (MinkowskiSpace N) = (2 : ℕ∞) ^ n ∧
        (unitDistGraph (MinkowskiSpace N)).chromaticNumber = (2 : ℕ∞) ^ n :=
  typicalNormDenseChromaticConjectureAt_iff.mp (hconj n)

end TypicalNormConjecture

end Papers.arxiv_2607_19946
