module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.MainTheorem

/-!
# Disconnected Domains and Non-Continuous Endpoint Counterexamples

Formalization of Section 5, Item 4 (`orderembedreal.tex`, lines 1281–1284) of Peter Šemrl's
paper, proved under standard Lean axioms:

* **Disconnected domains**: gluing criterion for order embeddings on `(0, I) ∪ (2 I, 3 I)`
  (`remark_disconnected_domain_gluing`) and failure of any single Möbius representation on
  `(0, I) ∪ (2 I, 3 I)` for `n ≥ 2` (`remark_disconnected_domain_counterexample`).
* **Non-open closed intervals**: endpoint modification `endpointModifiedMap E F` on `[0, I]`
  sending `0 ↦ E ≤ 0`, `I ↦ F ≥ I`, and `X ↦ X` on `[0, I] \ {0, I}`, proving it is an order
  embedding (`remark_endpoint_modified_isOrderEmbedding`) that can be discontinuous at both `0`
  and `I` (`remark_noncontinuous_endpoint_counterexample`).

## Main declarations

* `remark_disconnected_domain_gluing`, `remark_disconnected_domain_counterexample`.
* `endpointModifiedMap`, `remark_endpoint_modified_isOrderEmbedding`,
  `remark_noncontinuous_endpoint_counterexample`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, Section 5):
* Item 4 (lines 1281–1284): `remark_disconnected_domain_gluing`,
  `remark_disconnected_domain_counterexample`, `endpointModifiedMap`,
  `remark_endpoint_modified_isOrderEmbedding`, `remark_noncontinuous_endpoint_counterexample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

section Remark4Counterexamples

private lemma tendsto_one_div_add_two_zero_d :
    Filter.Tendsto (fun k : ℕ ↦ 1 / (k + 2 : ℝ)) Filter.atTop (nhds 0) := by
  rw [show (fun k : ℕ ↦ 1 / (k + 2 : ℝ)) = fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1) by
    ext k; push_cast; ring]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)

private lemma scalar_mem_openMatrixInterval_01_d {n : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t • (1 : SymmetricMatrix n) ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := by
  rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
  refine ⟨by simpa [coe_zero_symm, sub_zero, coe_smul_symm, coe_one_symm] using
      Matrix.PosDef.one.smul ht0, ?_⟩
  have hmat : ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
      (t • (1 : SymmetricMatrix n) : SymmetricMatrix n) = (1 - t) • 1 := by ext i j; simp; ring
  rw [hmat]; exact Matrix.PosDef.one.smul (sub_pos.mpr ht1)

private lemma smul_one_eq_smul_one_iff {n : ℕ} (hn : 1 ≤ n) {s t : ℝ} :
    s • (1 : SymmetricMatrix n) = t • 1 ↔ s = t :=
  ⟨fun h ↦ by
    have h00 := congr_fun (congr_fun (congrArg (fun M : SymmetricMatrix n ↦
      (M : Matrix (Fin n) (Fin n) ℝ)) h) ⟨0, hn⟩) ⟨0, hn⟩
    simpa using h00, fun h ↦ by subst h; rfl⟩

private lemma openMatrixInterval_zero_one_lt_two_three {n : ℕ} (hn : 1 ≤ n)
    {X Y : SymmetricMatrix n}
    (hX : X ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1)
    (hY : Y ∈ OpenMatrixInterval ((2 : ℝ) • (1 : SymmetricMatrix n)) ((3 : ℝ) • 1)) :
    X ≤ Y ∧ ¬ Y ≤ X := by
  have h1le2 : (1 : SymmetricMatrix n) ≤ (2 : ℝ) • 1 := by
    rw [symm_le_iff, coe_smul_symm, coe_one_symm]
    have hmat : (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - 1 = 1 := by ext i j; simp; ring
    rw [hmat]; exact Matrix.PosDef.one.posSemidef
  refine ⟨hX.2.le.trans (h1le2.trans hY.1.le), fun hYX ↦ ?_⟩
  have hstrict : StrictlyLoewnerLT ((2 : ℝ) • (1 : SymmetricMatrix n)) 1 :=
    hY.1.trans (StrictlyLoewnerLT.le_trans hYX hX.2)
  let e₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by have := congr_fun h ⟨0, hn⟩; simp [e₀] at this
  have hq := (strictlyLoewnerLT_iff.mp hstrict).dotProduct_mulVec_pos he₀
  have hmat : ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
      ((2 : ℝ) • (1 : SymmetricMatrix n) : SymmetricMatrix n) = -1 := by ext i j; simp; ring
  rw [hmat, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, star_trivial] at hq
  have hdot1 : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct, Pi.single_apply]
  linarith

private lemma strict_lt_of_openMatrixInterval_glued {n : ℕ} (hn : 1 ≤ n)
    {φ₁ : OpenMatrixInterval (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    {φ₂ : OpenMatrixInterval ((2 : ℝ) • (1 : SymmetricMatrix n)) ((3 : ℝ) • 1) →
      SymmetricMatrix n}
    (hφ₁ : IsOrderEmbeddingOn (OpenMatrixInterval 0 1) φ₁)
    (hcomp : ∀ X Y, φ₁ X ≤ φ₂ Y)
    (X : OpenMatrixInterval (0 : SymmetricMatrix n) 1)
    (Y : OpenMatrixInterval ((2 : ℝ) • (1 : SymmetricMatrix n)) ((3 : ℝ) • 1)) :
    ¬ φ₂ Y ≤ φ₁ X := by
  intro hle
  let X' : SymmetricMatrix n := (1 / 2 : ℝ) • (X.1 + 1)
  have h0X : (X.1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
    simpa [strictlyLoewnerLT_iff] using X.2.1
  have hX1 : ((1 : Matrix (Fin n) (Fin n) ℝ) - X.1).PosDef := strictlyLoewnerLT_iff.mp X.2.2
  have hdiff_eq : (X' : Matrix (Fin n) (Fin n) ℝ) - X.1 =
      (1 / 2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ) - X.1) := by ext i j; simp [X']; ring
  have hX'_mem : X' ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := by
    rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
    refine ⟨?_, ?_⟩
    · have hmat : (X' : Matrix (Fin n) (Fin n) ℝ) - (0 : SymmetricMatrix n) =
          (1 / 2 : ℝ) • ((X.1 : Matrix (Fin n) (Fin n) ℝ) + 1) := by ext i j; simp [X']; ring
      rw [hmat]; exact (h0X.add Matrix.PosDef.one).smul (by norm_num)
    · have hmat : ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - X' =
          (1 / 2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ) - X.1) := by ext i j; simp [X']; ring
      rw [hmat]; exact hX1.smul (by norm_num)
  have hXX' : X ≤ ⟨X', hX'_mem⟩ := by
    change X.1 ≤ X'; rw [symm_le_iff, hdiff_eq]; exact hX1.posSemidef.smul (by norm_num)
  have hX_ne : X ≠ ⟨X', hX'_mem⟩ := fun heq ↦ by
    have hdiff : (X' : Matrix (Fin n) (Fin n) ℝ) - X.1 = 0 := by
      rw [congrArg Subtype.val heq, sub_self]
    have hpd : ((1 / 2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ) - X.1)).PosDef :=
      hX1.smul (by norm_num)
    rw [← hdiff_eq, hdiff] at hpd
    let e₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
    have he₀ : e₀ ≠ 0 := fun h ↦ by have := congr_fun h ⟨0, hn⟩; simp [e₀] at this
    simpa using hpd.dotProduct_mulVec_pos he₀
  exact hX_ne (hφ₁.injective
    (le_antisymm ((hφ₁ X ⟨X', hX'_mem⟩).mp hXX') ((hcomp ⟨X', hX'_mem⟩ Y).trans hle)))

/-- **Section 5, Item 4 (disconnected gluing)**: On `(0, I) ∪ (2 I, 3 I)` (`1 ≤ n`), a map `φ` is
an order embedding if and only if its restrictions `φ₁` to `(0, I)` and `φ₂` to `(2 I, 3 I)` are
order embeddings satisfying `φ₁(X) ≤ φ₂(Y)` for all `X ∈ (0, I)` and `Y ∈ (2 I, 3 I)`. -/
theorem remark_disconnected_domain_gluing {n : ℕ} (hn : 1 ≤ n)
    (φ₁ : OpenMatrixInterval (0 : SymmetricMatrix n) 1 → SymmetricMatrix n)
    (φ₂ : OpenMatrixInterval ((2 : ℝ) • (1 : SymmetricMatrix n)) ((3 : ℝ) • 1) →
      SymmetricMatrix n) :
    let D : Set (SymmetricMatrix n) :=
      OpenMatrixInterval (0 : SymmetricMatrix n) 1 ∪
        OpenMatrixInterval ((2 : ℝ) • 1) ((3 : ℝ) • 1)
    let φ : D → SymmetricMatrix n := fun Z ↦
      @dite _ (Z.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1) (Classical.propDecidable _)
        (fun hZ ↦ φ₁ ⟨Z.1, hZ⟩) (fun hZ ↦ φ₂ ⟨Z.1, Z.2.resolve_left hZ⟩)
    IsOrderEmbeddingOn D φ ↔
      IsOrderEmbeddingOn (OpenMatrixInterval 0 1) φ₁ ∧
      IsOrderEmbeddingOn (OpenMatrixInterval ((2 : ℝ) • 1) ((3 : ℝ) • 1)) φ₂ ∧
      ∀ (X : OpenMatrixInterval (0 : SymmetricMatrix n) 1)
        (Y : OpenMatrixInterval ((2 : ℝ) • (1 : SymmetricMatrix n)) ((3 : ℝ) • 1)),
        φ₁ X ≤ φ₂ Y := by
  classical
  intro D φ
  have hnot_mem : ∀ {Y : SymmetricMatrix n},
      Y ∈ OpenMatrixInterval ((2 : ℝ) • (1 : SymmetricMatrix n)) ((3 : ℝ) • 1) →
      Y ∉ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := fun {Y} hY hY0 ↦
    (openMatrixInterval_zero_one_lt_two_three hn hY0 hY).2 le_rfl
  have hφ_left : ∀ X : OpenMatrixInterval (0 : SymmetricMatrix n) 1,
      φ ⟨X.1, Or.inl X.2⟩ = φ₁ X := fun X ↦ dite_eq_left X.2
  have hφ_right : ∀ Y : OpenMatrixInterval ((2 : ℝ) • (1 : SymmetricMatrix n)) ((3 : ℝ) • 1),
      φ ⟨Y.1, Or.inr Y.2⟩ = φ₂ Y := fun Y ↦ dite_eq_right (hnot_mem Y.2)
  refine ⟨fun hφ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hφ₁, hφ₂, hcomp⟩ ↦ ?_⟩
  · rw [isOrderEmbeddingOn_iff]; intro X₁ X₂
    have h := isOrderEmbeddingOn_iff.mp hφ ⟨X₁.1, Or.inl X₁.2⟩ ⟨X₂.1, Or.inl X₂.2⟩
    rwa [hφ_left X₁, hφ_left X₂] at h
  · rw [isOrderEmbeddingOn_iff]; intro Y₁ Y₂
    have h := isOrderEmbeddingOn_iff.mp hφ ⟨Y₁.1, Or.inr Y₁.2⟩ ⟨Y₂.1, Or.inr Y₂.2⟩
    rwa [hφ_right Y₁, hφ_right Y₂] at h
  · intro X Y; rw [← hφ_left X, ← hφ_right Y]
    exact (isOrderEmbeddingOn_iff.mp hφ ⟨X.1, Or.inl X.2⟩ ⟨Y.1, Or.inr Y.2⟩).mp
      (openMatrixInterval_zero_one_lt_two_three hn X.2 Y.2).1
  · rw [isOrderEmbeddingOn_iff]; intro Z₁ Z₂
    rcases Z₁.2 with hZ₁ | hZ₁ <;> rcases Z₂.2 with hZ₂ | hZ₂
    · have h1 : Z₁ = ⟨Z₁.1, Or.inl hZ₁⟩ := Subtype.ext rfl
      have h2 : Z₂ = ⟨Z₂.1, Or.inl hZ₂⟩ := Subtype.ext rfl
      rw [h1, h2, hφ_left ⟨Z₁.1, hZ₁⟩, hφ_left ⟨Z₂.1, hZ₂⟩]; exact hφ₁ ⟨Z₁.1, hZ₁⟩ ⟨Z₂.1, hZ₂⟩
    · have h1 : Z₁ = ⟨Z₁.1, Or.inl hZ₁⟩ := Subtype.ext rfl
      have h2 : Z₂ = ⟨Z₂.1, Or.inr hZ₂⟩ := Subtype.ext rfl
      rw [h1, h2, hφ_left ⟨Z₁.1, hZ₁⟩, hφ_right ⟨Z₂.1, hZ₂⟩]
      exact ⟨fun _ ↦ hcomp ⟨Z₁.1, hZ₁⟩ ⟨Z₂.1, hZ₂⟩,
        fun _ ↦ (openMatrixInterval_zero_one_lt_two_three hn hZ₁ hZ₂).1⟩
    · have h1 : Z₁ = ⟨Z₁.1, Or.inr hZ₁⟩ := Subtype.ext rfl
      have h2 : Z₂ = ⟨Z₂.1, Or.inl hZ₂⟩ := Subtype.ext rfl
      rw [h1, h2, hφ_right ⟨Z₁.1, hZ₁⟩, hφ_left ⟨Z₂.1, hZ₂⟩]
      exact ⟨fun h ↦ False.elim ((openMatrixInterval_zero_one_lt_two_three hn hZ₂ hZ₁).2 h),
        fun h ↦ False.elim
          (strict_lt_of_openMatrixInterval_glued hn hφ₁ hcomp ⟨Z₂.1, hZ₂⟩ ⟨Z₁.1, hZ₁⟩ h)⟩
    · have h1 : Z₁ = ⟨Z₁.1, Or.inr hZ₁⟩ := Subtype.ext rfl
      have h2 : Z₂ = ⟨Z₂.1, Or.inr hZ₂⟩ := Subtype.ext rfl
      rw [h1, h2, hφ_right ⟨Z₁.1, hZ₁⟩, hφ_right ⟨Z₂.1, hZ₂⟩]; exact hφ₂ ⟨Z₁.1, hZ₁⟩ ⟨Z₂.1, hZ₂⟩

/-- **Section 5, Item 4 (disconnected counterexample)**: For `2 ≤ n`, the piecewise order
embedding `φ` on `(0, I) ∪ (2 I, 3 I)` defined by `φ(X) = X` on `(0, I)` and
`φ(X) = X + 2 I` on `(2 I, 3 I)` cannot be represented by any single Möbius formula
`T (X A + I)⁻¹ X Tᵀ + B`. -/
theorem remark_disconnected_domain_counterexample {n : ℕ} (hn : 2 ≤ n) :
    let D : Set (SymmetricMatrix n) :=
      OpenMatrixInterval (0 : SymmetricMatrix n) 1 ∪
        OpenMatrixInterval ((2 : ℝ) • 1) ((3 : ℝ) • 1)
    ∃ φ : D → SymmetricMatrix n,
      IsOrderEmbeddingOn D φ ∧
      ¬ ∃ (T : Matrix (Fin n) (Fin n) ℝ) (A B : SymmetricMatrix n),
        IsUnit T ∧
        ∀ (X : SymmetricMatrix n) (hX : X ∈ D),
          X ∈ domainW A ∧
          ((φ ⟨X, hX⟩ : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
            mobiusMat T A X + B := by
  classical
  intro D
  let φ₁ : OpenMatrixInterval (0 : SymmetricMatrix n) 1 → SymmetricMatrix n := Subtype.val
  let φ₂ : OpenMatrixInterval ((2 : ℝ) • (1 : SymmetricMatrix n)) ((3 : ℝ) • 1) →
      SymmetricMatrix n := fun Y ↦ Y.1 + (2 : ℝ) • 1
  let φ : D → SymmetricMatrix n := fun Z ↦
    @dite _ (Z.1 ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1) (Classical.propDecidable _)
      (fun hZ ↦ φ₁ ⟨Z.1, hZ⟩) (fun hZ ↦ φ₂ ⟨Z.1, Z.2.resolve_left hZ⟩)
  have hn1 : 1 ≤ n := by omega
  have hφ_emb : IsOrderEmbeddingOn D φ := by
    refine (remark_disconnected_domain_gluing hn1 φ₁ φ₂).mpr
      ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ (add_le_add_iff_right ((2 : ℝ) • (1 : SymmetricMatrix n))).symm,
        fun X Y ↦ (openMatrixInterval_zero_one_lt_two_three hn1 X.2 Y.2).1.trans
          (le_add_of_nonneg_right (by
            rw [symm_le_iff, coe_zero_symm, sub_zero, coe_smul_symm, coe_one_symm]
            exact Matrix.PosDef.one.posSemidef.smul (by norm_num)))⟩
  refine ⟨φ, hφ_emb, ?_⟩
  rintro ⟨T, A, B, hT, hrep⟩
  have hφ_01 : ∀ (X : SymmetricMatrix n) (hX : X ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1),
      (X : Matrix (Fin n) (Fin n) ℝ) = mobiusMat T A X + B := fun X hX ↦ by
    have h := (hrep X (Or.inl hX)).2
    rwa [show φ ⟨X, Or.inl hX⟩ = X from dite_eq_left hX] at h
  have hφ_23 : ∀ (Y : SymmetricMatrix n)
      (hY : Y ∈ OpenMatrixInterval ((2 : ℝ) • (1 : SymmetricMatrix n)) ((3 : ℝ) • 1)),
      ((Y + (2 : ℝ) • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
        mobiusMat T A Y + B := fun Y hY ↦ by
    have hnot : Y ∉ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := fun hY0 ↦
      (openMatrixInterval_zero_one_lt_two_three hn1 hY0 hY).2 le_rfl
    have h := (hrep Y (Or.inr hY)).2
    rwa [show φ ⟨Y, Or.inr hY⟩ = Y + (2 : ℝ) • 1 from dite_eq_right hnot] at h
  have hB0 : B = 0 := by
    let Xseq : ℕ → SymmetricMatrix n := fun k ↦ (1 / (k + 2 : ℝ)) • 1
    have hX_mem : ∀ k : ℕ, Xseq k ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1 := fun k ↦
      scalar_mem_openMatrixInterval_01_d (by positivity) (by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])
    have hX_tend : Filter.Tendsto (fun k ↦ (Xseq k : Matrix (Fin n) (Fin n) ℝ))
        Filter.atTop (nhds 0) := by
      simpa [Xseq] using tendsto_one_div_add_two_zero_d.smul
        (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℝ)))
    have hXA_tend : Filter.Tendsto (fun k ↦ (Xseq k : Matrix (Fin n) (Fin n) ℝ) * A + 1)
        Filter.atTop (nhds 1) := by
      simpa using (hX_tend.mul tendsto_const_nhds).add tendsto_const_nhds
    have hdet_tend : Filter.Tendsto
        (fun k ↦ ((Xseq k : Matrix (Fin n) (Fin n) ℝ) * A + 1).det) Filter.atTop (nhds 1) := by
      simpa [Function.comp_def] using (continuous_id.matrix_det.tendsto 1).comp hXA_tend
    have hadj_tend : Filter.Tendsto
        (fun k ↦ ((Xseq k : Matrix (Fin n) (Fin n) ℝ) * A + 1).adjugate)
        Filter.atTop (nhds (1 : Matrix (Fin n) (Fin n) ℝ).adjugate) :=
      (continuous_id.matrix_adjugate.tendsto 1).comp hXA_tend
    have hinv_tend : Filter.Tendsto
        (fun k ↦ ((Xseq k : Matrix (Fin n) (Fin n) ℝ) * A + 1)⁻¹)
        Filter.atTop (nhds (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
      simpa [Matrix.adjugate_one] using (hdet_tend.inv₀ one_ne_zero).smul hadj_tend
    have hmob_tend : Filter.Tendsto
        (fun k ↦ mobiusMat T A (Xseq k) + B)
        Filter.atTop (nhds (B : Matrix (Fin n) (Fin n) ℝ)) := by
      simpa [mobiusMat_def] using
        ((((tendsto_const_nhds.mul hinv_tend).mul hX_tend).mul tendsto_const_nhds).add
          tendsto_const_nhds)
    have hseq_eq : (fun k ↦ (Xseq k : Matrix (Fin n) (Fin n) ℝ)) =
        fun k ↦ mobiusMat T A (Xseq k) + B := funext fun k ↦ hφ_01 (Xseq k) (hX_mem k)
    rw [hseq_eq] at hX_tend
    exact ext_symm (tendsto_nhds_unique hmob_tend hX_tend)
  have hgram : ∀ {t : ℝ}, 0 < t → t < 1 →
      t • (A : Matrix (Fin n) (Fin n) ℝ) + 1 = Tᵀ * T := fun {t} ht0 ht1 ↦ by
    have ht_mem := scalar_mem_openMatrixInterval_01_d (n := n) ht0 ht1
    have hW := (mem_domainW_iff).mp (hrep (t • 1) (Or.inl ht_mem)).1
    have heq := hφ_01 (t • 1) ht_mem
    rw [hB0, coe_zero_symm, add_zero, mobiusMat_def] at heq
    have hmul : ((t • (1 : SymmetricMatrix n) : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ) * A + 1 = t • (A : Matrix (Fin n) (Fin n) ℝ) + 1 := by simp
    rw [hmul] at hW heq
    rw [coe_smul_symm, coe_one_symm] at heq
    have hcancel : T * (t • (A : Matrix (Fin n) (Fin n) ℝ) + 1)⁻¹ * Tᵀ = 1 := by
      have heq' : t • (1 : Matrix (Fin n) (Fin n) ℝ) =
          t • (T * (t • (A : Matrix (Fin n) (Fin n) ℝ) + 1)⁻¹ * Tᵀ) := by
        calc t • (1 : Matrix (Fin n) (Fin n) ℝ) =
            T * (t • (A : Matrix (Fin n) (Fin n) ℝ) + 1)⁻¹ *
              (t • (1 : Matrix (Fin n) (Fin n) ℝ)) * Tᵀ := heq
          _ = t • (T * (t • (A : Matrix (Fin n) (Fin n) ℝ) + 1)⁻¹ * Tᵀ) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      simpa [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul] using (congr_arg (t⁻¹ • ·) heq').symm
    let _ : Invertible T := hT.invertible
    let _ : Invertible Tᵀ :=
      ((Matrix.isUnit_iff_isUnit_det _).mpr
        (by simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _).mp hT)).invertible
    let _ : Invertible (t • (A : Matrix (Fin n) (Fin n) ℝ) + 1) := hW.invertible
    have hinv_eq : (t • (A : Matrix (Fin n) (Fin n) ℝ) + 1)⁻¹ = T⁻¹ * (Tᵀ)⁻¹ := by
      calc (t • (A : Matrix (Fin n) (Fin n) ℝ) + 1)⁻¹
        _ = T⁻¹ * (T * (t • (A : Matrix (Fin n) (Fin n) ℝ) + 1)⁻¹ * Tᵀ) * (Tᵀ)⁻¹ := by
            simp only [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
            rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
        _ = T⁻¹ * (1 : Matrix (Fin n) (Fin n) ℝ) * (Tᵀ)⁻¹ := by rw [hcancel]
        _ = T⁻¹ * (Tᵀ)⁻¹ := by rw [Matrix.mul_one]
    have hprod : T⁻¹ * (Tᵀ)⁻¹ * (Tᵀ * T) = 1 := by
      calc T⁻¹ * (Tᵀ)⁻¹ * (Tᵀ * T)
        _ = T⁻¹ * ((Tᵀ)⁻¹ * Tᵀ * T) := by simp only [Matrix.mul_assoc]
        _ = T⁻¹ * (1 * T) := by rw [Matrix.inv_mul_of_invertible]
        _ = T⁻¹ * T := by rw [Matrix.one_mul]
        _ = 1 := Matrix.inv_mul_of_invertible T
    calc t • (A : Matrix (Fin n) (Fin n) ℝ) + 1
      _ = (t • (A : Matrix (Fin n) (Fin n) ℝ) + 1) * 1 := (Matrix.mul_one _).symm
      _ = (t • (A : Matrix (Fin n) (Fin n) ℝ) + 1) * (T⁻¹ * (Tᵀ)⁻¹ * (Tᵀ * T)) := by rw [hprod]
      _ = (t • (A : Matrix (Fin n) (Fin n) ℝ) + 1) * (t • (A : Matrix (Fin n) (Fin n) ℝ) + 1)⁻¹ *
            (Tᵀ * T) := by rw [← hinv_eq, Matrix.mul_assoc]
      _ = Tᵀ * T := by rw [Matrix.mul_inv_of_invertible, Matrix.one_mul]
  have hhalf := hgram (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hthird := hgram (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  have hA0 : (A : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    have hsub : (1 / 6 : ℝ) • (A : Matrix (Fin n) (Fin n) ℝ) = 0 := by
      have h1 : (1 / 6 : ℝ) • (A : Matrix (Fin n) (Fin n) ℝ) =
          ((1 / 2 : ℝ) • (A : Matrix (Fin n) (Fin n) ℝ) + 1) -
            ((1 / 3 : ℝ) • (A : Matrix (Fin n) (Fin n) ℝ) + 1) := by ext i j; simp; ring
      rw [h1, hhalf, hthird, sub_self]
    simpa [smul_smul] using congr_arg ((6 : ℝ) • ·) hsub
  have hTTt : T * Tᵀ = 1 := by
    have hTtT : Tᵀ * T = 1 := by rw [← hhalf, hA0, smul_zero, zero_add]
    let _ : Invertible T := hT.invertible
    have hTt_eq : Tᵀ = T⁻¹ := by
      calc Tᵀ = Tᵀ * (T * T⁻¹) := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
        _ = (Tᵀ * T) * T⁻¹ := by rw [Matrix.mul_assoc]
        _ = T⁻¹ := by rw [hTtT, Matrix.one_mul]
    rw [hTt_eq, Matrix.mul_inv_of_invertible]
  have h52_mem : (5 / 2 : ℝ) • (1 : SymmetricMatrix n) ∈
      OpenMatrixInterval ((2 : ℝ) • (1 : SymmetricMatrix n)) ((3 : ℝ) • 1) := by
    rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
    refine ⟨?_, ?_⟩
    · have hmat : ((5 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) - (2 : ℝ) • 1 =
          (1 / 2 : ℝ) • 1 := by ext i j; simp; ring
      rw [coe_smul_symm, coe_smul_symm, coe_one_symm, hmat]
      exact Matrix.PosDef.one.smul (by norm_num)
    · have hmat : (3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (5 / 2 : ℝ) • 1 =
          (1 / 2 : ℝ) • 1 := by ext i j; simp; ring
      rw [coe_smul_symm, coe_smul_symm, coe_one_symm, hmat]
      exact Matrix.PosDef.one.smul (by norm_num)
  have h52 := hφ_23 ((5 / 2 : ℝ) • 1) h52_mem
  rw [hB0, coe_zero_symm, add_zero, mobiusMat_def, hA0, Matrix.mul_zero, zero_add, inv_one,
    Matrix.mul_one, coe_add_symm, coe_smul_symm, coe_one_symm, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hTTt] at h52
  have h00 := congr_fun (congr_fun h52 ⟨0, by omega⟩) ⟨0, by omega⟩
  simp at h00

/-- Map obtained from the identity on `[0, I] \ {0, I}` by replacing `0` with `E ≤ 0` and `I`
with `F ≥ I`. -/
noncomputable def endpointModifiedMap {n : ℕ} (E F : SymmetricMatrix n)
    (X : Set.Icc (0 : SymmetricMatrix n) 1) : SymmetricMatrix n :=
  @ite _ (X.1 = 0) (Classical.propDecidable _) E
    (@ite _ (X.1 = 1) (Classical.propDecidable _) F X.1)

/-- For `E ≤ 0` and `1 ≤ F`, `endpointModifiedMap E F` is an order embedding on `[0, I]`. -/
theorem remark_endpoint_modified_isOrderEmbedding {n : ℕ} {E F : SymmetricMatrix n}
    (hE : E ≤ 0) (hF : 1 ≤ F) :
    IsOrderEmbeddingOn (Set.Icc (0 : SymmetricMatrix n) 1) (endpointModifiedMap E F) := by
  classical
  rw [isOrderEmbeddingOn_iff]; intro X Y
  by_cases hn0 : n = 0
  · subst hn0; obtain rfl := Subsingleton.elim X Y; simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have h01 : (0 : SymmetricMatrix n) ≠ 1 := fun h01 ↦ by
      have h10 : (0 : ℝ) • (1 : SymmetricMatrix n) = (1 : ℝ) • 1 := by rwa [zero_smul, one_smul]
      exact absurd ((smul_one_eq_smul_one_iff hpos).mp h10) (by norm_num)
    have hnot10 : ¬ (1 : SymmetricMatrix n) ≤ 0 := fun h10 ↦ h01 (le_antisymm zero_le_one_symm h10)
    change X.1 ≤ Y.1 ↔ endpointModifiedMap E F X ≤ endpointModifiedMap E F Y
    dsimp only [endpointModifiedMap]
    by_cases hX0 : X.1 = 0 <;> by_cases hY0 : Y.1 = 0
    · simp [hX0, hY0]
    · by_cases hY1 : Y.1 = 1
      · simp only [hX0, ↓reduceIte, hY1, h01.symm]
        exact ⟨fun _ ↦ hE.trans (zero_le_one_symm.trans hF), fun _ ↦ zero_le_one_symm⟩
      · simp [hX0, hY0, hY1, Y.2.1, hE.trans Y.2.1]
    · by_cases hX1 : X.1 = 1
      · simp only [↓reduceIte, hX1, hY0, h01.symm]
        exact ⟨fun h ↦ False.elim (hnot10 h),
          fun hFE ↦ False.elim (hnot10 (hF.trans (hFE.trans hE)))⟩
      · simp only [hX0, ↓reduceIte, hX1, hY0]
        exact ⟨fun h ↦ False.elim (hX0 (le_antisymm h X.2.1)),
          fun h ↦ False.elim (hX0 (le_antisymm (h.trans hE) X.2.1))⟩
    · by_cases hX1 : X.1 = 1 <;> by_cases hY1 : Y.1 = 1
      · simp only [↓reduceIte, hX1, hY1, h01.symm]
        exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
      · simp only [↓reduceIte, hX1, hY0, hY1, h01.symm]
        exact ⟨fun h ↦ False.elim (hY1 (le_antisymm Y.2.2 h)),
          fun h ↦ False.elim (hY1 (le_antisymm Y.2.2 (hF.trans h)))⟩
      · simp only [hX0, ↓reduceIte, hX1, hY1, h01.symm]
        exact ⟨fun _ ↦ X.2.2.trans hF, fun _ ↦ X.2.2⟩
      · simp [hX0, hX1, hY0, hY1]

/-- **Section 5, Item 4 (non-continuous endpoint witness)**: For `1 ≤ n`, `E = -1`, `F = 2 • 1`,
`endpointModifiedMap E F` is an order embedding on `[0, I]` agreeing with the identity on
`[0, I] \ {0, I}` that is discontinuous at both `0` and `I`. -/
theorem remark_noncontinuous_endpoint_counterexample {n : ℕ} (hn : 1 ≤ n) :
    ∃ φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n,
      IsOrderEmbeddingOn (Set.Icc (0 : SymmetricMatrix n) 1) φ ∧
      (∀ X : Set.Icc (0 : SymmetricMatrix n) 1, X.1 ≠ 0 → X.1 ≠ 1 → φ X = X.1) ∧
      ¬ ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩ ∧
      ¬ ContinuousAt φ ⟨1, one_mem_Icc_zero_one⟩ := by
  classical
  let E : SymmetricMatrix n := -1
  let F : SymmetricMatrix n := (2 : ℝ) • 1
  have hE : E ≤ 0 := by
    rw [symm_le_iff, coe_zero_symm, zero_sub, coe_neg_symm, neg_neg, coe_one_symm]
    exact Matrix.PosDef.one.posSemidef
  have hF : 1 ≤ F := by
    rw [symm_le_iff, coe_smul_symm, coe_one_symm]
    have hmat : (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - 1 = 1 := by ext i j; simp; ring
    rw [hmat]; exact Matrix.PosDef.one.posSemidef
  let φ := endpointModifiedMap E F
  have h01 : (0 : SymmetricMatrix n) ≠ 1 := fun h01 ↦ by
    have h10 : (0 : ℝ) • (1 : SymmetricMatrix n) = (1 : ℝ) • 1 := by rwa [zero_smul, one_smul]
    exact absurd ((smul_one_eq_smul_one_iff hn).mp h10) (by norm_num)
  have hφ_int : ∀ X : Set.Icc (0 : SymmetricMatrix n) 1, X.1 ≠ 0 → X.1 ≠ 1 → φ X = X.1 :=
    fun X h0 h1 ↦ by simp [φ, endpointModifiedMap, h0, h1]
  have hne0 : ∀ {t : ℝ}, t ≠ 0 → t • (1 : SymmetricMatrix n) ≠ 0 := fun ht h0 ↦ ht (by
    rw [← zero_smul ℝ (1 : SymmetricMatrix n)] at h0; exact (smul_one_eq_smul_one_iff hn).mp h0)
  have hne1 : ∀ {t : ℝ}, t ≠ 1 → t • (1 : SymmetricMatrix n) ≠ 1 := fun ht h1 ↦
    ht ((smul_one_eq_smul_one_iff hn).mp (h1.trans (one_smul ℝ (1 : SymmetricMatrix n)).symm))
  have hk_lt1 : ∀ k : ℕ, 1 / (k + 2 : ℝ) < 1 := fun k ↦ by
    rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnot0 : ¬ ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩ := fun hcont ↦ by
    let Xseq : ℕ → Set.Icc (0 : SymmetricMatrix n) 1 := fun k ↦
      ⟨(1 / (k + 2 : ℝ)) • 1, openMatrixInterval_subset_Icc 0 1
        (scalar_mem_openMatrixInterval_01_d (by positivity) (hk_lt1 k))⟩
    have hX_tend : Filter.Tendsto Xseq Filter.atTop (nhds ⟨0, zero_mem_Icc_zero_one⟩) := by
      rw [tendsto_subtype_rng]
      simpa [Xseq] using tendsto_one_div_add_two_zero_d.smul
        (tendsto_const_nhds (x := (1 : SymmetricMatrix n)))
    have hφ_eq : φ ∘ Xseq = fun k ↦ (Xseq k).1 := funext fun k ↦
      hφ_int (Xseq k) (hne0 (by positivity)) (hne1 (hk_lt1 k).ne)
    have hφ_tend := hcont.tendsto.comp hX_tend
    rw [hφ_eq] at hφ_tend
    have heq := tendsto_nhds_unique (tendsto_subtype_rng.mp hX_tend) hφ_tend
    rw [show φ ⟨0, zero_mem_Icc_zero_one⟩ = E by simp [φ, endpointModifiedMap]] at heq
    have h10 : (-1 : ℝ) • (1 : SymmetricMatrix n) = (0 : ℝ) • 1 := by
      rw [neg_one_smul, zero_smul]; exact heq.symm
    exact absurd ((smul_one_eq_smul_one_iff hn).mp h10) (by norm_num)
  have hnot1 : ¬ ContinuousAt φ ⟨1, one_mem_Icc_zero_one⟩ := fun hcont ↦ by
    let Yseq : ℕ → Set.Icc (0 : SymmetricMatrix n) 1 := fun k ↦
      ⟨(1 - 1 / (k + 2 : ℝ)) • 1, openMatrixInterval_subset_Icc 0 1
        (scalar_mem_openMatrixInterval_01_d (sub_pos.mpr (hk_lt1 k))
          (by linarith [show (0 : ℝ) < 1 / (k + 2 : ℝ) by positivity]))⟩
    have hY_tend : Filter.Tendsto Yseq Filter.atTop (nhds ⟨1, one_mem_Icc_zero_one⟩) := by
      rw [tendsto_subtype_rng]
      simpa [Yseq] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_two_zero_d).smul
          (tendsto_const_nhds (x := (1 : SymmetricMatrix n)))
    have hφ_eq : φ ∘ Yseq = fun k ↦ (Yseq k).1 := funext fun k ↦
      hφ_int (Yseq k) (hne0 (sub_pos.mpr (hk_lt1 k)).ne')
        (hne1 (by linarith [show (0 : ℝ) < 1 / (k + 2 : ℝ) by positivity]))
    have hφ_tend := hcont.tendsto.comp hY_tend
    rw [hφ_eq] at hφ_tend
    have heq := tendsto_nhds_unique (tendsto_subtype_rng.mp hY_tend) hφ_tend
    rw [show φ ⟨1, one_mem_Icc_zero_one⟩ = F by simp [φ, endpointModifiedMap, h01.symm]] at heq
    have h21 : (2 : ℝ) • (1 : SymmetricMatrix n) = (1 : ℝ) • 1 := by
      rw [one_smul]; exact heq.symm
    exact absurd ((smul_one_eq_smul_one_iff hn).mp h21) (by norm_num)
  exact ⟨φ, remark_endpoint_modified_isOrderEmbedding hE hF, hφ_int, hnot0, hnot1⟩

end Remark4Counterexamples

end Papers.arxiv_2606_20126
