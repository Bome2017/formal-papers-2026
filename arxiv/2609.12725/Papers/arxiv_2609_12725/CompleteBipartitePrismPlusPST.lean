module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarojini Mohapatra, Hiranmoy Pal,
   "Fractional revival in complementary prisms of graphs", arXiv:2609.12725,
   https://arxiv.org/abs/2609.12725v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12725.CompleteBipartitePrismPST

import Mathlib.NumberTheory.Real.Irrational

/-!
# Plus Perfect State Transfer in Complete Bipartite Complementary Prisms

Second half of Section 4.2 (`\label{6s4}`, lines 711–757) of Mohapatra and Pal (*Fractional revival
in complementary prisms of graphs*, `arXiv:2609.12725`): plus PST characterizations for the
complementary prism `(completeBipartiteGraph (Fin n) (Fin n)).complementaryPrism` relative to `L`,
`A`, and `Q`.

## Main declarations

- **Theorem L733**: `completeBipartite_symm_complementaryPrism_plus_diffPart_pst_lap_iff`,
  `completeBipartite_two_complementaryPrism_plus_lap_pstAt`,
  `completeBipartite_two_complementaryPrism_plus_lap_pst`.
- **Theorem `\label{6t13}`**: `pathGraph_four_not_hasPlusPST_adj`,
  `completeBipartite_symm_complementaryPrism_not_hasPlusPST_adj`.
- **Remark L753 & Theorem L755**: `pathGraph_four_plusPST_signless`,
  `completeBipartite_symm_complementaryPrism_not_hasPlusPST_signless`,
  `completeBipartite_symm_complementaryPrism_hasPlusPST_signless_iff`.

## Source correspondence

Corresponds to Section 4.2 (lines 711–757) of `ComplementaryPrism2026.tex` (`arXiv:2609.12725`).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_12725

/-! ### 1. Combinatorial, Spectral, and Irrationality Helpers -/

section Helpers

private lemma completeBipartiteGraph_neighborFinset_inl (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (a : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inl a) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext (x | y) <;> simp

private lemma completeBipartiteGraph_neighborFinset_inr (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (b : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).neighborFinset (.inr b) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by ext (x | y) <;> simp

private lemma completeBipartiteGraph_degree_inl (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (a : Fin m) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (.inl a) = n := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, completeBipartiteGraph_neighborFinset_inl,
    Finset.card_map, Finset.card_fin]

private lemma completeBipartiteGraph_degree_inr (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (b : Fin n) :
    (completeBipartiteGraph (Fin m) (Fin n)).degree (.inr b) = m := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, completeBipartiteGraph_neighborFinset_inr,
    Finset.card_map, Finset.card_fin]

private lemma completeBipartiteGraph_symm_isRegular (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] :
    (completeBipartiteGraph (Fin n) (Fin n)).IsRegularOfDegree n := by
  rintro (a | b) <;> [exact completeBipartiteGraph_degree_inl n n a;
    exact completeBipartiteGraph_degree_inr n n b]

private lemma completeBipartiteGraph_adjMatrix_mulVec_inl {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (u : Fin m ⊕ Fin n → ℝ)
    (a : Fin m) :
    ((completeBipartiteGraph (Fin m) (Fin n)).adjMatrix ℝ *ᵥ u) (.inl a) =
      ∑ b : Fin n, u (.inr b) := by
  simp [SimpleGraph.adjMatrix_mulVec_apply, completeBipartiteGraph_neighborFinset_inl]

private lemma completeBipartiteGraph_adjMatrix_mulVec_inr {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (u : Fin m ⊕ Fin n → ℝ)
    (b : Fin n) :
    ((completeBipartiteGraph (Fin m) (Fin n)).adjMatrix ℝ *ᵥ u) (.inr b) =
      ∑ a : Fin m, u (.inl a) := by
  simp [SimpleGraph.adjMatrix_mulVec_apply, completeBipartiteGraph_neighborFinset_inr]

private lemma completeBipartiteGraph_degMatrix_mulVec {m n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (u : Fin m ⊕ Fin n → ℝ) :
    (completeBipartiteGraph (Fin m) (Fin n)).degMatrix ℝ *ᵥ u =
      Sum.elim (fun a ↦ (n : ℝ) * u (.inl a)) (fun b ↦ (m : ℝ) * u (.inr b)) := by
  ext (a | b)
  · simp [SimpleGraph.degMatrix, Matrix.mulVec_diagonal, completeBipartiteGraph_degree_inl]
  · simp [SimpleGraph.degMatrix, Matrix.mulVec_diagonal, completeBipartiteGraph_degree_inr]

private def completeBipartite_symm_one_iso_top :
    completeBipartiteGraph (Fin 1) (Fin 1) ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun | .inl _ => 0 | .inr _ => 1
  invFun | 0 => .inl 0 | 1 => .inr 0
  left_inv := by rintro (x | x) <;> fin_cases x <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl
  map_rel_iff' {x y} := by rcases x with a | b <;> rcases y with c | d <;> simp

private lemma plusState_symm {V : Type*} [DecidableEq V] (a b : V) :
    plusState a b = plusState b a := by ext v; simp [plusState_apply, add_comm]

private lemma linearIndependent_plusState_of_ne {V : Type*} [DecidableEq V]
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    LinearIndependent ℝ ![plusState a b, plusState c d] := by
  rw [Fintype.linearIndependent_iff]; intro f hf
  have hs : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hsum (v : V) : f 0 * plusState a b v + f 1 * plusState c d v = 0 := by
    simpa [Fin.sum_univ_two] using congrFun hf v
  have hne_pt : ∃ v : V, (v = a ∨ v = b) ∧ v ≠ c ∧ v ≠ d := by
    by_cases hac : a = c
    · exact ⟨b, Or.inr rfl, fun hbc ↦ hab (hac.trans hbc.symm), fun hbd ↦ hne (Or.inl ⟨hac, hbd⟩)⟩
    · by_cases had : a = d
      · exact ⟨b, Or.inr rfl, fun hbc ↦ hne (Or.inr ⟨had, hbc⟩), fun hbd ↦ hab (had.trans hbd.symm)⟩
      · exact ⟨a, Or.inl rfl, hac, had⟩
  obtain ⟨v, hvab, hvc, hvd⟩ := hne_pt
  have hf0 : f 0 = 0 := by
    have hv := hsum v
    rcases hvab with rfl | rfl <;>
      simp only [plusState_apply, ↓reduceIte, hab, hab.symm, hvc, hvd, zero_add, add_zero,
        mul_zero, mul_one] at hv <;> exact (mul_eq_zero.mp hv).resolve_right hs
  have hf1 : f 1 = 0 := by
    have hv := hsum c
    simp only [hf0, zero_mul, zero_add, plusState_apply, ↓reduceIte, hcd, add_zero, mul_one] at hv
    exact (mul_eq_zero.mp hv).resolve_right hs
  intro i; fin_cases i <;> [exact hf0; exact hf1]

private lemma hasRealPST_symm {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {u v : V → ℝ} (h : HasRealPST M u v) :
    HasRealPST M v u :=
  let ⟨τ, hτ⟩ := (hasRealPST_def M u v).mp h; (hasRealPST_def M v u).mpr ⟨τ, hτ.symm hM⟩

private lemma dotProduct_ne_zero_of_ne_zero {V : Type*} [Fintype V] {v : V → ℝ} (hv : v ≠ 0) :
    v ⬝ᵥ v ≠ 0 := by
  intro h0; apply hv; ext x
  have hle := Finset.single_le_sum (f := fun y : V ↦ v y ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ x)
  rw [(by simpa [dotProduct, sq] using h0 : ∑ y : V, v y ^ 2 = 0)] at hle
  exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))

private lemma spectrumFinset_mem_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {v : V → ℝ} {θ : ℝ}
    (hv0 : v ≠ 0) (hv : M *ᵥ v = θ • v) : θ ∈ hM.spectrumFinset :=
  hM.activeEigenvalues_subset_spectrumFinset (WithLp.toLp 2 v)
    ((mem_activeEigenvalues_iff_exists_eigenvector hM v θ).mpr
      ⟨v, hv, dotProduct_ne_zero_of_ne_zero hv0⟩)

private lemma dotProduct_eq_zero_of_eigenvector {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hSymm : M.IsSymm) {x y : V → ℝ} {θ μ : ℝ}
    (hx : M *ᵥ x = θ • x) (hy : M *ᵥ y = μ • y) (hne : θ ≠ μ) : x ⬝ᵥ y = 0 := by
  have h1 : (M *ᵥ x) ⬝ᵥ y = θ * (x ⬝ᵥ y) := by rw [hx, smul_dotProduct, smul_eq_mul]
  have h2 : (M *ᵥ x) ⬝ᵥ y = μ * (x ⬝ᵥ y) := by
    rw [← hSymm.eq, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hy, dotProduct_smul,
      smul_eq_mul]
  exact (mul_eq_zero.mp (by linarith : (θ - μ) * (x ⬝ᵥ y) = 0)).resolve_left (sub_ne_zero.mpr hne)

private lemma not_isSquare_two : ¬ IsSquare 2 :=
  irrational_sqrt_natCast_iff.mp irrational_sqrt_two

private lemma not_isSquare_five : ¬ IsSquare 5 := fun ⟨r, hr⟩ ↦ by
  rcases lt_trichotomy r 2 with h | rfl | h <;> nlinarith [hr]

private lemma not_isSquare_sq_add_four {d : ℕ} (hd : 1 ≤ d) : ¬ IsSquare (d ^ 2 + 4) := by
  rintro ⟨r, hr⟩; have hsq : d ^ 2 + 4 = r ^ 2 := by simpa [sq] using hr
  have hdr : d < r := by nlinarith
  by_cases hd3 : 3 ≤ d
  · have hrd : r < d + 1 := by nlinarith
    omega
  · have hr3 : r < 3 := by nlinarith
    interval_cases d <;> interval_cases r; omega

private lemma not_isSquare_sq_add_one {d : ℕ} (hd : 1 ≤ d) : ¬ IsSquare (d ^ 2 + 1) := by
  rintro ⟨r, hr⟩; have hdr : d < r := by nlinarith [hr]
  have hrd : r < d + 1 := by nlinarith [hr]
  omega

private lemma irrational_rat_div_of_irrational {q : ℚ} (hq : q ≠ 0) {x : ℝ}
    (hx : Irrational x) : Irrational ((q : ℝ) / x) := by
  simpa [div_eq_mul_inv] using hx.inv.ratCast_mul hq

private lemma irrational_rat_add_rat_mul_sqrt {q c : ℚ} (hc : c ≠ 0) {m : ℕ}
    (hm : ¬ IsSquare m) : Irrational ((q : ℝ) + (c : ℝ) * Real.sqrt m) :=
  ((irrational_sqrt_natCast_iff.mpr hm).ratCast_mul hc).ratCast_add q

private lemma ne_zero_one_add_sub_of_irrational {x : ℝ} (hx : Irrational x) :
    x ≠ 0 ∧ 1 + x ≠ 0 ∧ 1 - x ≠ 0 :=
  ⟨by simpa using hx.ne_rat 0, fun h ↦ hx.ne_rat (-1) (by push_cast; linarith),
    fun h ↦ hx.ne_rat 1 (by push_cast; linarith)⟩

private lemma not_isPeriodicReal_of_sum_ratio_irrational {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {u : V → ℝ} (hu : u ≠ 0) {μ₁ μ₂ ν₁ ν₂ ρ σ : ℝ}
    (hμ₁ : μ₁ ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hμ₂ : μ₂ ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hν₁ : ν₁ ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hν₂ : ν₂ ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hρ : ρ ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hσ : σ ∈ hM.activeEigenvalues (WithLp.toLp 2 u)) (hne : ρ ≠ σ)
    (hirr : Irrational (((μ₁ - μ₂) + (ν₁ - ν₂)) / (ρ - σ))) : ¬ IsPeriodicReal M u := by
  intro hper; have hr := (isPeriodicReal_iff_ratio_condition hM hu).mp hper
  rw [ratioCondition_def] at hr
  obtain ⟨q₁, hq₁⟩ := hr μ₁ hμ₁ μ₂ hμ₂ ρ hρ σ hσ hne
  obtain ⟨q₂, hq₂⟩ := hr ν₁ hν₁ ν₂ hν₂ ρ hρ σ hσ hne
  exact hirr.ne_rat (q₁ + q₂) (by push_cast; rw [← hq₁, ← hq₂]; ring)

private def liftCopy {V : Type*} (copy : Bool) (x : V) : V ⊕ V := if copy then .inl x else .inr x

private lemma liftCopy_injective {V : Type*} (copy : Bool) :
    Function.Injective (liftCopy (V := V) copy) := fun _ _ h ↦ by
  cases copy <;> simp only [liftCopy, Bool.false_eq_true, ↓reduceIte,
    Sum.inl.injEq, Sum.inr.injEq] at h <;> exact h

private lemma sumElim_liftCopy {V : Type*} (copy : Bool) (f : V → ℝ) (c : ℝ) (x : V) :
    Sum.elim f (c • f) (liftCopy copy x) = (if copy then 1 else c) * f x := by
  cases copy <;> simp [liftCopy]

private lemma activeEigenvalues_of_elim {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix (V ⊕ V) (V ⊕ V) ℝ} (hM : M.IsHermitian) {x y : V ⊕ V} {f : V → ℝ} {c θ : ℝ}
    (heig : M *ᵥ Sum.elim f (c • f) = θ • Sum.elim f (c • f))
    (hdot : Sum.elim f (c • f) x + Sum.elim f (c • f) y ≠ 0) :
    θ ∈ hM.activeEigenvalues (WithLp.toLp 2 (plusState x y)) :=
  (mem_activeEigenvalues_iff_exists_eigenvector hM _ θ).mpr
    ⟨_, heig, by rw [plusState_dotProduct]; exact mul_ne_zero (by positivity) hdot⟩

private lemma activeEigenvalues_of_elim_sameCopy {n : ℕ}
    {M : Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ℝ}
    (hM : M.IsHermitian) (copy : Bool) (a b : Fin n) {f : Fin n ⊕ Fin n → ℝ} {c θ : ℝ}
    (heig : M *ᵥ Sum.elim f (c • f) = θ • Sum.elim f (c • f))
    (hc : c ≠ 0) (hf : f (.inl a) + f (.inr b) ≠ 0) :
    θ ∈ hM.activeEigenvalues
      (WithLp.toLp 2 (plusState (liftCopy copy (.inl a)) (liftCopy copy (.inr b)))) :=
  activeEigenvalues_of_elim hM heig (by
    simp only [sumElim_liftCopy, ← mul_add]; refine mul_ne_zero ?_ hf; cases copy <;> simp [hc])

private lemma not_sameCopy_diffPart_dot {n : ℕ} {x y : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)}
    (hnd : ∀ copy : Bool, ∀ a b : Fin n,
      ¬ ((x = liftCopy copy (.inl a) ∧ y = liftCopy copy (.inr b)) ∨
         (x = liftCopy copy (.inr b) ∧ y = liftCopy copy (.inl a))))
    {f : Fin n ⊕ Fin n → ℝ} {ε c : ℝ} (hf1 : ∀ a, f (.inl a) = 1)
    (hf2 : ∀ b, f (.inr b) = ε) (hε : ε = 1 ∨ ε = -1)
    (hc : c ≠ 0) (h1c : 1 + c ≠ 0) (h1mc : 1 - c ≠ 0) :
    Sum.elim f (c • f) x + Sum.elim f (c • f) y ≠ 0 := by
  let g : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ ε)
  have hf : f = g := by
    ext (a | b)
    · exact hf1 a
    · exact hf2 b
  rw [hf]; change Sum.elim g (fun z ↦ c * g z) x + Sum.elim g (fun z ↦ c * g z) y ≠ 0
  rcases hε with rfl | rfl <;>
    (rcases x with (a | b) | (a | b) <;> rcases y with (a' | b') | (a' | b'))
  all_goals first
    | exact absurd (Or.inl ⟨rfl, rfl⟩) (hnd true _ _)
    | exact absurd (Or.inr ⟨rfl, rfl⟩) (hnd true _ _)
    | exact absurd (Or.inl ⟨rfl, rfl⟩) (hnd false _ _)
    | exact absurd (Or.inr ⟨rfl, rfl⟩) (hnd false _ _)
    | (intro h; dsimp [g] at h; first
        | linarith | exact hc (by linarith) | exact h1c (by linarith) | exact h1mc (by linarith))

private noncomputable def centeredUnit {n : ℕ} (a : Fin n) : Fin n → ℝ :=
  fun x ↦ (if x = a then 1 else 0) - 1 / (n : ℝ)

private lemma sum_centeredUnit {n : ℕ} (hn : 1 ≤ n) (a : Fin n) :
    ∑ x : Fin n, centeredUnit a x = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp [centeredUnit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hnR]; ring

private lemma centeredUnit_apply_self_ne_zero {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    centeredUnit a a ≠ 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  simp only [centeredUnit, ↓reduceIte, ne_eq]; intro h
  have hmul := congrArg (· * (n : ℝ)) (sub_eq_zero.mp h)
  rw [one_div_mul_cancel hnR] at hmul; linarith

private lemma centeredUnit_inl_eig {n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] (hn : 1 ≤ n) (a : Fin n) :
    let G := completeBipartiteGraph (Fin n) (Fin n)
    let u₀ : Fin n ⊕ Fin n → ℝ := Sum.elim (centeredUnit a) 0
    u₀ ⬝ᵥ (1 : Fin n ⊕ Fin n → ℝ) = 0 ∧ G.adjMatrix ℝ *ᵥ u₀ = (0 : ℝ) • u₀ ∧
      G.signlessLapMatrix ℝ *ᵥ u₀ = (n : ℝ) • u₀ := by
  intro G u₀; have hsum := sum_centeredUnit hn a; dsimp [G]
  have hadj : (completeBipartiteGraph (Fin n) (Fin n)).adjMatrix ℝ *ᵥ u₀ = (0 : ℝ) • u₀ := by
    ext (x | y)
    · rw [completeBipartiteGraph_adjMatrix_mulVec_inl]; simp [u₀]
    · rw [completeBipartiteGraph_adjMatrix_mulVec_inr]; simp [u₀, hsum]
  refine ⟨by simp [u₀, dotProduct, Fintype.sum_sum_type, hsum], hadj, ?_⟩
  rw [SimpleGraph.signlessLapMatrix_def, Matrix.add_mulVec, completeBipartiteGraph_degMatrix_mulVec,
    hadj, zero_smul, add_zero]
  ext (x | y) <;> simp [u₀]

private lemma bipartiteSign_eig {n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] :
    let G := completeBipartiteGraph (Fin n) (Fin n)
    let w : Fin n ⊕ Fin n → ℝ := Sum.elim (1 : Fin n → ℝ) (-1 : Fin n → ℝ)
    w ⬝ᵥ (1 : Fin n ⊕ Fin n → ℝ) = 0 ∧ G.adjMatrix ℝ *ᵥ w = (-(n : ℝ)) • w ∧
      G.signlessLapMatrix ℝ *ᵥ w = (0 : ℝ) • w := by
  intro G w; dsimp [G]
  have hadj : (completeBipartiteGraph (Fin n) (Fin n)).adjMatrix ℝ *ᵥ w = (-(n : ℝ)) • w := by
    ext (x | y)
    · rw [completeBipartiteGraph_adjMatrix_mulVec_inl]; simp [w]
    · rw [completeBipartiteGraph_adjMatrix_mulVec_inr]; simp [w]
  refine ⟨by simp [w, dotProduct, Fintype.sum_sum_type], hadj, ?_⟩
  rw [SimpleGraph.signlessLapMatrix_def, Matrix.add_mulVec, completeBipartiteGraph_degMatrix_mulVec,
    hadj]
  ext (x | y) <;> simp [w]

end Helpers

/-! ### 2. Laplacian Plus PST in `K_{n,n} \overline{K_{n,n}}` (Theorem L733) -/

section TheoremL733

private noncomputable def lapE0 (n : ℕ) : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → ℝ :=
  (1 / (2 * Real.sqrt 2 * (n : ℝ))) • Sum.elim (1 : Fin n ⊕ Fin n → ℝ) (1 : Fin n ⊕ Fin n → ℝ)

private noncomputable def lapE2 (n : ℕ) : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → ℝ :=
  (1 / (2 * Real.sqrt 2 * (n : ℝ))) • Sum.elim (1 : Fin n ⊕ Fin n → ℝ) (-1 : Fin n ⊕ Fin n → ℝ)

private noncomputable def lapW {n : ℕ} (a b : Fin n) : Fin n ⊕ Fin n → ℝ :=
  (1 / (2 * Real.sqrt 2)) • Sum.elim (centeredUnit a) (centeredUnit b)

private noncomputable def lapEn {n : ℕ} (a b : Fin n) : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → ℝ :=
  Sum.elim (lapW a b) (lapW a b)

private noncomputable def lapEn2 {n : ℕ} (a b : Fin n) : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → ℝ :=
  Sum.elim (lapW a b) (-lapW a b)

private lemma lapPlus_decomp {n : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] (hn : 2 ≤ n) (a b : Fin n) :
    let M := graphMatrix (completeBipartiteGraph (Fin n) (Fin n)).complementaryPrism .lap
    (M *ᵥ lapE0 n = (0 : ℝ) • lapE0 n ∧ M *ᵥ lapE2 n = (2 : ℝ) • lapE2 n ∧
      M *ᵥ lapEn a b = (n : ℝ) • lapEn a b ∧ M *ᵥ lapEn2 a b = ((n : ℝ) + 2) • lapEn2 a b) ∧
    (lapE0 n ≠ 0 ∧ lapE2 n ≠ 0 ∧ lapEn a b ≠ 0) ∧
    (lapE0 n - lapE2 n + lapEn a b - lapEn2 a b = plusState (.inr (.inl a)) (.inr (.inr b))) ∧
    (∀ t : ℝ, matrixWalk M t *ᵥ (Complex.ofReal ∘ plusState (.inl (.inl a)) (.inl (.inr b))) =
      Complex.exp (Complex.I * (t : ℂ) * ((0 : ℝ) : ℂ)) • (Complex.ofReal ∘ lapE0 n) +
      Complex.exp (Complex.I * (t : ℂ) * ((2 : ℝ) : ℂ)) • (Complex.ofReal ∘ lapE2 n) +
      Complex.exp (Complex.I * (t : ℂ) * ((n : ℝ) : ℂ)) • (Complex.ofReal ∘ lapEn a b) +
      Complex.exp (Complex.I * (t : ℂ) * (((n : ℝ) + 2 : ℝ) : ℂ)) •
        (Complex.ofReal ∘ lapEn2 a b)) := by
  intro M
  let G := completeBipartiteGraph (Fin n) (Fin n)
  let w := lapW a b
  have hM := graphMatrix_isHermitian G.complementaryPrism .lap
  have hn1 : 1 ≤ n := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hw1 : w ⬝ᵥ (1 : Fin n ⊕ Fin n → ℝ) = 0 := by
    simp [w, lapW, dotProduct, Fintype.sum_sum_type, ← Finset.mul_sum,
      sum_centeredUnit hn1 a, sum_centeredUnit hn1 b]
  have hw_lap : G.lapMatrix ℝ *ᵥ w = (n : ℝ) • w := by
    dsimp [G, w, lapW]
    rw [Matrix.mulVec_smul, SimpleGraph.lapMatrix, Matrix.sub_mulVec,
      completeBipartiteGraph_degMatrix_mulVec]
    ext (x | y)
    · rw [Pi.smul_apply, Pi.sub_apply, Sum.elim_inl, completeBipartiteGraph_adjMatrix_mulVec_inl]
      simp [sum_centeredUnit hn1 b]; ring
    · rw [Pi.smul_apply, Pi.sub_apply, Sum.elim_inr, completeBipartiteGraph_adjMatrix_mulVec_inr]
      simp [sum_centeredUnit hn1 a]; ring
  have hcard : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * (n : ℝ) := by
    simp [Fintype.card_sum]; ring
  have hw_compl : Gᶜ.lapMatrix ℝ *ᵥ w = (n : ℝ) • w := by
    rw [G.lapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hw1 hw_lap, hcard]; congr 1; ring
  have hmul (u₁ u₂ : Fin n ⊕ Fin n → ℝ) :
      Matrix.fromBlocks (G.lapMatrix ℝ + 1) (-1) (-1) (Gᶜ.lapMatrix ℝ + 1) *ᵥ Sum.elim u₁ u₂ =
        Sum.elim ((G.lapMatrix ℝ + 1) *ᵥ u₁ + (-1) *ᵥ u₂)
          ((-1) *ᵥ u₁ + (Gᶜ.lapMatrix ℝ + 1) *ᵥ u₂) := by
    ext (i | i) <;> simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have he0_eig : M *ᵥ lapE0 n = (0 : ℝ) • lapE0 n := by
    dsimp [M, lapE0]; rw [graphMatrix_lap, Matrix.mulVec_smul,
      G.lapMatrix_complementaryPrism_mulVec_zero, smul_zero, zero_smul]
  have he2_eig : M *ᵥ lapE2 n = (2 : ℝ) • lapE2 n := by
    dsimp [M, lapE2]; rw [graphMatrix_lap, Matrix.mulVec_smul,
      G.lapMatrix_complementaryPrism_mulVec_two, smul_comm]
  have hen_eig : M *ᵥ lapEn a b = (n : ℝ) • lapEn a b := by
    dsimp [M, lapEn]; rw [graphMatrix_lap, G.lapMatrix_complementaryPrism (R := ℝ), hmul,
      Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
      Matrix.one_mulVec, hw_lap, hw_compl]
    ext (i | i) <;> simp [w]
  have hen2_eig : M *ᵥ lapEn2 a b = ((n : ℝ) + 2) • lapEn2 a b := by
    dsimp [M, lapEn2]; rw [graphMatrix_lap, G.lapMatrix_complementaryPrism (R := ℝ), hmul,
      Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.one_mulVec, hw_lap, hw_compl]
    ext (i | i) <;> simp [w] <;> ring
  have hs0 : (1 / (2 * Real.sqrt 2 * (n : ℝ)) : ℝ) ≠ 0 := by positivity
  have he0_ne : lapE0 n ≠ 0 := fun h0 ↦ hs0 (by simpa [lapE0] using congrFun h0 (.inl (.inl a)))
  have he2_ne : lapE2 n ≠ 0 := fun h0 ↦ hs0 (by simpa [lapE2] using congrFun h0 (.inl (.inl a)))
  have hen_ne : lapEn a b ≠ 0 := fun h0 ↦ by
    have ha := congrFun h0 (.inl (.inl a))
    simp only [lapEn, lapW, Sum.elim_inl, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      mul_eq_zero] at ha
    exact centeredUnit_apply_self_ne_zero hn a (ha.resolve_left (by positivity))
  have hu : lapE0 n + lapE2 n + lapEn a b + lapEn2 a b =
      plusState (.inl (.inl a)) (.inl (.inr b)) := by
    ext ((x | y) | z)
    · simp only [Pi.add_apply, lapE0, lapE2, lapEn, lapEn2, lapW, centeredUnit, plusState_apply,
        Sum.elim_inl, Pi.smul_apply, Pi.one_apply, smul_eq_mul, Sum.inl.injEq, reduceCtorEq,
        ↓reduceIte, add_zero]
      field_simp [hs2, hnR]; split_ifs <;> ring
    · simp only [Pi.add_apply, lapE0, lapE2, lapEn, lapEn2, lapW, centeredUnit, plusState_apply,
        Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.one_apply, smul_eq_mul, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_add]
      field_simp [hs2, hnR]; split_ifs <;> ring
    · simp [lapE0, lapE2, lapEn, lapEn2, plusState_apply]
  have hv : lapE0 n - lapE2 n + lapEn a b - lapEn2 a b =
      plusState (.inr (.inl a)) (.inr (.inr b)) := by
    ext (z | (x | y))
    · simp [lapE0, lapE2, lapEn, lapEn2, plusState_apply]
    · simp only [Pi.sub_apply, Pi.add_apply, lapE0, lapE2, lapEn, lapEn2, lapW, centeredUnit,
        plusState_apply, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.one_apply, Pi.neg_apply,
        smul_eq_mul, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero]
      field_simp [hs2, hnR]; split_ifs <;> ring
    · simp only [Pi.sub_apply, Pi.add_apply, lapE0, lapE2, lapEn, lapEn2, lapW, centeredUnit,
        plusState_apply, Sum.elim_inr, Pi.smul_apply, Pi.one_apply, Pi.neg_apply, smul_eq_mul,
        Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_add]
      field_simp [hs2, hnR]; split_ifs <;> ring
  refine ⟨⟨he0_eig, he2_eig, hen_eig, hen2_eig⟩, ⟨he0_ne, he2_ne, hen_ne⟩, hv, fun t ↦ ?_⟩
  have huC : Complex.ofReal ∘ plusState (.inl (.inl a)) (.inl (.inr b)) =
      (Complex.ofReal ∘ lapE0 n) + (Complex.ofReal ∘ lapE2 n) +
      (Complex.ofReal ∘ lapEn a b) + (Complex.ofReal ∘ lapEn2 a b) := by
    rw [← hu]; ext x; simp only [Function.comp_apply, Pi.add_apply, Complex.ofReal_add]
  rw [huC, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
    matrixWalk_mulVec_eigenvector hM he0_eig t, matrixWalk_mulVec_eigenvector hM he2_eig t,
    matrixWalk_mulVec_eigenvector hM hen_eig t, matrixWalk_mulVec_eigenvector hM hen2_eig t]

/-- **Theorem L733 (Part (a), `n > 2`)**: for two vertices `a, b` in opposite parts of `K_{n,n}`
with `n > 2`, the complementary prism `K_{n,n} \overline{K_{n,n}}` exhibits Laplacian PST between
`plusState (.inl (.inl a)) (.inl (.inr b))` and `plusState (.inr (.inl a)) (.inr (.inr b))` iff
`4 ∣ n`. -/
theorem completeBipartite_symm_complementaryPrism_plus_diffPart_pst_lap_iff (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] (hn : 2 < n) (a b : Fin n) :
    HasRealPST (graphMatrix (completeBipartiteGraph (Fin n) (Fin n)).complementaryPrism .lap)
      (plusState (.inl (.inl a)) (.inl (.inr b)))
      (plusState (.inr (.inl a)) (.inr (.inr b))) ↔ 4 ∣ n := by
  let G := completeBipartiteGraph (Fin n) (Fin n)
  let M := graphMatrix G.complementaryPrism .lap
  have hSymm := graphMatrix_isSymm G.complementaryPrism .lap
  let v := plusState (.inr (.inl a) : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) (.inr (.inr b))
  obtain ⟨⟨he0_eig, he2_eig, hen_eig, hen2_eig⟩, ⟨he0_ne, he2_ne, hen_ne⟩, hv_eq, hwalk_t⟩ :=
    lapPlus_decomp (by omega : 2 ≤ n) a b
  constructor
  · intro hpst
    obtain ⟨τ, hτ_at⟩ := (hasRealPST_def _ _ _).mp hpst
    obtain ⟨_, _, _, _, γ, _, hwalk⟩ := (hasRealPSTAt_def _ _ _ τ).mp hτ_at
    have hdot_C (x y : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → ℝ) :
        (Complex.ofReal ∘ x) ⬝ᵥ (Complex.ofReal ∘ y) = ((x ⬝ᵥ y : ℝ) : ℂ) := by
      simp [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    have hnR2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h02 := dotProduct_eq_zero_of_eigenvector hSymm he0_eig he2_eig (by norm_num)
    have h0n := dotProduct_eq_zero_of_eigenvector hSymm he0_eig hen_eig (by linarith)
    have h0n2 := dotProduct_eq_zero_of_eigenvector hSymm he0_eig hen2_eig (by linarith)
    have h2n := dotProduct_eq_zero_of_eigenvector hSymm he2_eig hen_eig (by linarith)
    have h2n2 := dotProduct_eq_zero_of_eigenvector hSymm he2_eig hen2_eig (by linarith)
    have hnn2 := dotProduct_eq_zero_of_eigenvector hSymm hen_eig hen2_eig (by linarith)
    have hvC : Complex.ofReal ∘ v = (Complex.ofReal ∘ lapE0 n) - (Complex.ofReal ∘ lapE2 n) +
        (Complex.ofReal ∘ lapEn a b) - (Complex.ofReal ∘ lapEn2 a b) := by
      rw [show v = lapE0 n - lapE2 n + lapEn a b - lapEn2 a b from hv_eq.symm]
      ext x; simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Complex.ofReal_add,
        Complex.ofReal_sub]
    have heq := (hwalk_t τ).symm.trans hwalk; rw [hvC] at heq
    have hγ1 : γ = 1 := by
      have hd := congrArg (fun z ↦ (Complex.ofReal ∘ lapE0 n) ⬝ᵥ z) heq
      simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot_C,
        h02, h0n, h0n2, Complex.ofReal_zero, mul_zero, add_zero, sub_zero, Complex.exp_zero,
        one_mul] at hd
      exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (dotProduct_ne_zero_of_ne_zero he0_ne))
        (hd.symm.trans (one_mul _).symm)
    have hexp2 : Complex.exp (Complex.I * (τ : ℂ) * (2 : ℂ)) = -1 := by
      have hd := congrArg (fun z ↦ (Complex.ofReal ∘ lapE2 n) ⬝ᵥ z) heq
      simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot_C,
        dotProduct_comm (lapE2 n) (lapE0 n), h02, h2n, h2n2, Complex.ofReal_zero, mul_zero,
        zero_add, add_zero, sub_zero, zero_sub, hγ1, one_mul] at hd
      simpa using mul_right_cancel₀
        (Complex.ofReal_ne_zero.mpr (dotProduct_ne_zero_of_ne_zero he2_ne))
        (by linear_combination hd)
    have hexpn : Complex.exp (Complex.I * (τ : ℂ) * ((n : ℝ) : ℂ)) = 1 := by
      have hd := congrArg (fun z ↦ (Complex.ofReal ∘ lapEn a b) ⬝ᵥ z) heq
      simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot_C,
        dotProduct_comm (lapEn a b) (lapE0 n), h0n, dotProduct_comm (lapEn a b) (lapE2 n), h2n,
        hnn2, Complex.ofReal_zero, mul_zero, zero_add, add_zero, sub_zero, hγ1, one_mul] at hd
      exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (dotProduct_ne_zero_of_ne_zero hen_ne))
        (hd.trans (one_mul _).symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (by
      rw [Complex.exp_add, hexp2, Complex.exp_pi_mul_I]; norm_num :
        Complex.exp (Complex.I * (τ : ℂ) * (2 : ℂ) + (Real.pi : ℂ) * Complex.I) = 1)
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexpn
    have hkR : 2 * τ + Real.pi = 2 * (k : ℝ) * Real.pi := by
      have h := congrArg Complex.im hk; simp at h; linarith
    have hmR : (n : ℝ) * τ = 2 * (m : ℝ) * Real.pi := by
      have h := congrArg Complex.im hm; simp at h; linarith
    have hpi : ((n : ℤ) * (2 * k - 1) : ℤ) * Real.pi = (4 * m : ℤ) * Real.pi := by
      push_cast; linear_combination 2 * hmR - (n : ℝ) * hkR
    have hZ : (n : ℤ) * (2 * k - 1) = 4 * m :=
      Int.cast_inj.mp (mul_right_cancel₀ Real.pi_ne_zero hpi)
    have hcop : IsCoprime ((2 : ℤ) ^ 2) (2 * k - 1) := IsCoprime.pow_left ⟨k, -1, by ring⟩
    exact Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_right ⟨m, hZ⟩)
  · rintro ⟨m, rfl⟩
    refine (hasRealPST_def _ _ _).mpr ⟨Real.pi / 2, (hasRealPSTAt_def _ _ _ _).mpr
      ⟨isRealPureState_plusState (by simp), isRealPureState_plusState (by simp),
        linearIndependent_plusState_of_ne (by simp) (by simp) (by simp), by positivity, 1,
        by norm_num, ?_⟩⟩
    rw [hwalk_t]
    have h2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) = -1 := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I
        by push_cast; ring, Complex.exp_pi_mul_I]
    have hn_exp :
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (((4 * m : ℕ) : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (((4 * m : ℕ) : ℝ) : ℂ) =
          ((m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    have hn2_exp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
        ((((4 * m : ℕ) : ℝ) + 2 : ℝ) : ℂ)) = -1 := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((((4 * m : ℕ) : ℝ) + 2 : ℝ) : ℂ) =
          ((m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I
          by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
    rw [h2, hn_exp, hn2_exp]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, neg_one_smul]
    rw [← hv_eq]
    ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Function.comp_apply,
      Complex.ofReal_add, Complex.ofReal_sub]; ring

/-- **Theorem L733 (Part (b), `n = 2`)**: at time `π / 2`, `K_{2,2} \overline{K_{2,2}}` exhibits
Laplacian PST between `plusState (.inl (.inl a)) (.inl (.inr b))` and
`plusState (.inr (.inl (a + 1))) (.inr (.inr (b + 1)))`. -/
theorem completeBipartite_two_complementaryPrism_plus_lap_pstAt (a b : Fin 2)
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    HasRealPSTAt (graphMatrix (completeBipartiteGraph (Fin 2) (Fin 2)).complementaryPrism .lap)
      (plusState (.inl (.inl a)) (.inl (.inr b)))
      (plusState (.inr (.inl (a + 1))) (.inr (.inr (b + 1)))) (Real.pi / 2) := by
  obtain ⟨_, _, _, hwalk_t⟩ := lapPlus_decomp (n := 2) (le_refl 2) a b
  have hfin2 (x c : Fin 2) :
      (1 : ℝ) - (if x = c then 1 else 0) = if x = c + 1 then 1 else 0 := by
    fin_cases x <;> fin_cases c <;> simp
  have hv_eq : lapE0 2 - lapE2 2 - lapEn a b + lapEn2 a b =
      plusState (.inr (.inl (a + 1))) (.inr (.inr (b + 1))) := by
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    ext (z | (x | y))
    · simp [lapE0, lapE2, lapEn, lapEn2, plusState_apply]
    · simp only [Pi.add_apply, Pi.sub_apply, lapE0, lapE2, lapEn, lapEn2, lapW, centeredUnit,
        plusState_apply, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.one_apply, Pi.neg_apply,
        smul_eq_mul, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero]
      rw [← hfin2 x a]; push_cast; field_simp [hs2]; split_ifs <;> ring
    · simp only [Pi.add_apply, Pi.sub_apply, lapE0, lapE2, lapEn, lapEn2, lapW, centeredUnit,
        plusState_apply, Sum.elim_inr, Pi.smul_apply, Pi.one_apply, Pi.neg_apply, smul_eq_mul,
        Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_add]
      rw [← hfin2 y b]; push_cast; field_simp [hs2]; split_ifs <;> ring
  refine (hasRealPSTAt_def _ _ _ (Real.pi / 2)).mpr
    ⟨isRealPureState_plusState (by simp), isRealPureState_plusState (by simp),
      linearIndependent_plusState_of_ne (by simp) (by simp) (by simp), by positivity, 1,
      by norm_num, ?_⟩
  rw [hwalk_t]
  have h2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ)) = -1 := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I
      by push_cast; ring, Complex.exp_pi_mul_I]
  have hn2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (((2 : ℕ) : ℝ) : ℂ)) = -1 := by
    simpa using h2
  have h4 :
      Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((((2 : ℕ) : ℝ) + 2 : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((((2 : ℕ) : ℝ) + 2 : ℝ) : ℂ) =
        ((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [h2, hn2, h4]; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
    neg_one_smul]
  rw [← hv_eq]; ext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Function.comp_apply,
    Complex.ofReal_add, Complex.ofReal_sub]; ring

/-- **Theorem L733 (Part (b) corollary)**: `K_{2,2} \overline{K_{2,2}}` exhibits Laplacian PST
between `plusState (.inl (.inl a)) (.inl (.inr b))` and
`plusState (.inr (.inl (a + 1))) (.inr (.inr (b + 1)))`. -/
theorem completeBipartite_two_complementaryPrism_plus_lap_pst (a b : Fin 2)
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    HasRealPST (graphMatrix (completeBipartiteGraph (Fin 2) (Fin 2)).complementaryPrism .lap)
      (plusState (.inl (.inl a)) (.inl (.inr b)))
      (plusState (.inr (.inl (a + 1))) (.inr (.inr (b + 1)))) :=
  (hasRealPST_def _ _ _).mpr
    ⟨Real.pi / 2, completeBipartite_two_complementaryPrism_plus_lap_pstAt a b⟩

end TheoremL733

/-! ### 3. Non-Existence of Adjacency Plus PST in `K_{n,n} \overline{K_{n,n}}` -/

section Theorem6t13

private lemma pathGraph_four_adj_mulVec (a b c d : ℝ) :
    graphMatrix (SimpleGraph.pathGraph 4) .adj *ᵥ ![a, b, c, d] = ![b, a + c, b + d, c] := by
  ext i
  fin_cases i <;>
    simp [graphMatrix_adj, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma not_hasPlusPST_pathGraph_four_adj_of_lt {a b c d : Fin 4}
    (hab : a < b) (hcd : c < d)
    (hpst : HasRealPST (graphMatrix (SimpleGraph.pathGraph 4) .adj)
      (plusState a b) (plusState c d)) : False := by
  let A := graphMatrix (SimpleGraph.pathGraph 4) .adj
  have hA := graphMatrix_isHermitian (SimpleGraph.pathGraph 4) .adj
  let s : ℝ := Real.sqrt 5
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_irr : Irrational s := irrational_sqrt_natCast_iff.mpr not_isSquare_five
  let φ : ℝ := (1 + s) / 2
  let ψ : ℝ := (1 - s) / 2
  have hφ2 : 1 + φ = φ * φ := by dsimp [φ]; nlinarith [hs2]
  have hψ2 : 1 + ψ = ψ * ψ := by dsimp [ψ]; nlinarith [hs2]
  let v1 : Fin 4 → ℝ := ![1, φ, φ, 1]
  let v2 : Fin 4 → ℝ := ![1, ψ, ψ, 1]
  let v3 : Fin 4 → ℝ := ![1, -ψ, ψ, -1]
  have hv1 : A *ᵥ v1 = φ • v1 := by
    rw [pathGraph_four_adj_mulVec]; ext i; fin_cases i <;> simp [v1] <;> linarith [hφ2]
  have hv2 : A *ᵥ v2 = ψ • v2 := by
    rw [pathGraph_four_adj_mulVec]; ext i; fin_cases i <;> simp [v2] <;> linarith [hψ2]
  have hv3 : A *ᵥ v3 = (-ψ) • v3 := by
    rw [pathGraph_four_adj_mulVec]; ext i; fin_cases i <;> simp [v3] <;> linarith [hψ2]
  have hnot_per : ∀ x y : Fin 4, x < y → ¬ ((x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 2)) →
      ¬ IsPeriodicReal A (plusState x y) := by
    intro x y hxy hother hper
    have hxy_cases : (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3) := by
      fin_cases x <;> fin_cases y <;> simp_all
    have hψ_irr : Irrational ψ := by
      rw [show ψ = (1 / 2 : ℚ) + (-1 / 2 : ℚ) * s by dsimp [ψ]; push_cast; ring]
      exact irrational_rat_add_rat_mul_sqrt (by norm_num) not_isSquare_five
    obtain ⟨_, h1pψ, h1mψ⟩ := ne_zero_one_add_sub_of_irrational hψ_irr
    have hv1_pos (z : Fin 4) : 0 < v1 z := by fin_cases z <;> dsimp [v1, φ, s] <;> positivity
    have hv2_val : v2 0 = 1 ∧ v2 1 = ψ ∧ v2 2 = ψ ∧ v2 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩
    have hv3_val : v3 0 = 1 ∧ v3 1 = -ψ ∧ v3 2 = ψ ∧ v3 3 = -1 := ⟨rfl, rfl, rfl, rfl⟩
    have hdots : v2 x + v2 y ≠ 0 ∧ v3 x + v3 y ≠ 0 := by
      rcases hxy_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        refine ⟨fun h ↦ h1pψ ?_, fun h ↦ ?_⟩ <;>
        first | linarith [hv2_val.1, hv2_val.2.1, hv2_val.2.2.1, hv2_val.2.2.2]
              | exact h1pψ (by linarith [hv3_val.1, hv3_val.2.1, hv3_val.2.2.1, hv3_val.2.2.2])
              | exact h1mψ (by linarith [hv3_val.1, hv3_val.2.1, hv3_val.2.2.1, hv3_val.2.2.2])
    have hact (v : Fin 4 → ℝ) (θ : ℝ) (hv : A *ᵥ v = θ • v) (hd : v x + v y ≠ 0) :
        θ ∈ hA.activeEigenvalues (WithLp.toLp 2 (plusState x y)) :=
      (mem_activeEigenvalues_iff_exists_eigenvector hA _ θ).mpr
        ⟨v, hv, by rw [plusState_dotProduct]; exact mul_ne_zero (by positivity) hd⟩
    have h1_act := hact v1 φ hv1 (add_pos (hv1_pos x) (hv1_pos y)).ne'
    have h2_act := hact v2 ψ hv2 hdots.1
    have h3_act := hact v3 (-ψ) hv3 hdots.2
    have hne_φψ : φ ≠ ψ := fun h0 ↦ hs_irr.ne_rat 0 (by dsimp [φ, ψ] at h0; push_cast; linarith)
    refine not_isPeriodicReal_of_ratio_irrational hA (isRealPureState_plusState hxy.ne).ne_zero
      h1_act h3_act h1_act h2_act hne_φψ (fun q hq ↦ ?_) hper
    have hq' : (1 : ℝ) / s = (q : ℝ) := by convert hq using 1; dsimp [φ, ψ]; ring
    exact (irrational_rat_div_of_irrational one_ne_zero hs_irr).ne_rat q (by simpa using hq')
  by_cases hab_spec : (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2)
  · by_cases hcd_spec : (c = 0 ∧ d = 3) ∨ (c = 1 ∧ d = 2)
    · have hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · obtain ⟨τ, hτ_at⟩ := (hasRealPST_def _ _ _).mp hpst
          exact (linearIndependent_pair_iff_ne_pm (isRealPureState_plusState hab.ne)
            (isRealPureState_plusState hcd.ne)).mp
            ((hasRealPSTAt_def _ _ _ τ).mp hτ_at).2.2.1 |>.1 rfl
        · omega
      have hsc := (areStronglyCospectralReal_plusState_iff hA hab.ne hcd.ne hne).mp
        (hpst.areStronglyCospectralReal hA)
      have hv1_ne : v1 ≠ 0 := fun h0 ↦ by simpa [v1] using congrFun h0 0
      obtain ⟨δ, hδ, hfun⟩ := hsc φ (spectrumFinset_mem_of_eigenvector hA hv1_ne hv1)
      have heq := hfun v1 hv1
      have hbad : (φ = 1 ∨ φ = -1) → False := fun h ↦ by
        have hs0 : 0 < s := by dsimp [s]; positivity
        rcases h with h | h <;> dsimp [φ] at h <;>
          [exact hs_irr.ne_rat 1 (by push_cast; linarith); linarith]
      rcases hab_spec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd_spec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals try exact hne (Or.inl ⟨rfl, rfl⟩)
      all_goals (simp only [v1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
                 exact hbad (by rcases hδ with rfl | rfl <;> [left; right] <;> linarith))
    · exact hnot_per c d hcd hcd_spec ((hasRealPST_symm hA hpst).isPeriodicReal hA)
  · exact hnot_per a b hab hab_spec (hpst.isPeriodicReal hA)

/-- **Theorem `\label{6t13}` (`n = 1` case, `P_4`)**: `pathGraph 4` has no adjacency plus PST. -/
theorem pathGraph_four_not_hasPlusPST_adj : ¬ HasPlusPST (SimpleGraph.pathGraph 4) .adj := by
  intro hpst
  obtain ⟨a, b, c, d, hab, hcd, hp⟩ := (hasPlusPST_def _ _).mp hpst
  rcases lt_or_gt_of_ne hab with hab' | hba <;> rcases lt_or_gt_of_ne hcd with hcd' | hdc
  · exact not_hasPlusPST_pathGraph_four_adj_of_lt hab' hcd' hp
  · rw [plusState_symm c d] at hp; exact not_hasPlusPST_pathGraph_four_adj_of_lt hab' hdc hp
  · rw [plusState_symm a b] at hp; exact not_hasPlusPST_pathGraph_four_adj_of_lt hba hcd' hp
  · rw [plusState_symm a b, plusState_symm c d] at hp
    exact not_hasPlusPST_pathGraph_four_adj_of_lt hba hdc hp

/-- **Theorem `\label{6t13}`**: for every `n : ℕ`, the complementary prism
`K_{n,n} \overline{K_{n,n}}` admits no adjacency perfect plus state transfer. -/
theorem completeBipartite_symm_complementaryPrism_not_hasPlusPST_adj (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] :
    ¬ HasPlusPST (completeBipartiteGraph (Fin n) (Fin n)).complementaryPrism .adj := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn; intro hpst; obtain ⟨x, _⟩ := (hasPlusPST_def _ _).mp hpst
    rcases x with (a | b) | (a | b) <;> exact Fin.elim0 (by assumption)
  · let e := (SimpleGraph.complementaryPrismMap completeBipartite_symm_one_iso_top).trans
      SimpleGraph.topFinTwoComplementaryPrismIsoPathGraphFour
    exact fun hpst ↦ pathGraph_four_not_hasPlusPST_adj ((iso_hasPlusPST_iff e .adj).mp hpst)
  · intro hpst; obtain ⟨x, y, _, _, hxy, _, hp⟩ := (hasPlusPST_def _ _).mp hpst
    let G := completeBipartiteGraph (Fin n) (Fin n)
    let M := graphMatrix G.complementaryPrism .adj
    have hM := graphMatrix_isHermitian G.complementaryPrism .adj
    have hper := hp.isPeriodicReal hM
    have hreg := completeBipartiteGraph_symm_isRegular n
    have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp [Fintype.card_sum, two_mul]
    let βP := SimpleGraph.prismAdjBetaPos (2 * n) n
    let βN := SimpleGraph.prismAdjBetaNeg (2 * n) n
    have hrad_β : (((2 * n : ℕ) : ℝ) - 1 - 2 * (n : ℝ)) ^ 2 + 4 = 5 := by push_cast; ring
    have hcP : Irrational (βP - (n : ℝ)) := by
      rw [show βP - (n : ℝ) = (-1 / 2 : ℚ) + (1 / 2 : ℚ) * Real.sqrt 5 by
        dsimp [βP]; rw [SimpleGraph.prismAdjBetaPos_def, hrad_β]; push_cast; ring]
      exact irrational_rat_add_rat_mul_sqrt (by norm_num) not_isSquare_five
    have hcN : Irrational (βN - (n : ℝ)) := by
      rw [show βN - (n : ℝ) = (-1 / 2 : ℚ) + (-1 / 2 : ℚ) * Real.sqrt 5 by
        dsimp [βN]; rw [SimpleGraph.prismAdjBetaNeg_def, hrad_β]; push_cast; ring]
      exact irrational_rat_add_rat_mul_sqrt (by norm_num) not_isSquare_five
    obtain ⟨hcβP, h1cβP, h1mcβP⟩ := ne_zero_one_add_sub_of_irrational hcP
    obtain ⟨hcβN, h1cβN, h1mcβN⟩ := ne_zero_one_add_sub_of_irrational hcN
    have hβP_eig : M *ᵥ Sum.elim (1 : Fin n ⊕ Fin n → ℝ) ((βP - (n : ℝ)) • 1) =
        βP • Sum.elim (1 : Fin n ⊕ Fin n → ℝ) ((βP - (n : ℝ)) • 1) := by
      simpa [M, hcard, graphMatrix_adj] using
        hreg.adjMatrix_complementaryPrism_mulVec_prismAdjBetaPos
    have hβN_eig : M *ᵥ Sum.elim (1 : Fin n ⊕ Fin n → ℝ) ((βN - (n : ℝ)) • 1) =
        βN • Sum.elim (1 : Fin n ⊕ Fin n → ℝ) ((βN - (n : ℝ)) • 1) := by
      simpa [M, hcard, graphMatrix_adj] using
        hreg.adjMatrix_complementaryPrism_mulVec_prismAdjBetaNeg
    have hβ_lt : βN < βP := SimpleGraph.prismAdjBetaNeg_lt_prismAdjBetaPos (2 * n) n
    by_cases hnd : ∀ copy : Bool, ∀ a b : Fin n,
        ¬ ((x = liftCopy copy (.inl a) ∧ y = liftCopy copy (.inr b)) ∨
           (x = liftCopy copy (.inr b) ∧ y = liftCopy copy (.inl a)))
    · have hu_ne : plusState x y ≠ 0 := (isRealPureState_plusState hxy).ne_zero
      let αmP := SimpleGraph.prismAdjAlphaPos (-(n : ℝ))
      let αmN := SimpleGraph.prismAdjAlphaNeg (-(n : ℝ))
      have hrad_α : (2 * (-(n : ℝ)) + 1) ^ 2 + 4 = (((2 * n - 1 : ℕ) : ℝ) ^ 2 + 4) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
      have hsq_α : ¬ IsSquare ((2 * n - 1) ^ 2 + 4) :=
        not_isSquare_sq_add_four (by omega : 1 ≤ 2 * n - 1)
      let qm : ℚ := (2 * (n : ℤ) - 1) / 2
      have hdP_irr : Irrational (αmP - (-(n : ℝ))) := by
        rw [show αmP - (-(n : ℝ)) = (qm : ℝ) + (1 / 2 : ℚ) * Real.sqrt (((2 * n - 1) ^ 2 + 4 : ℕ))
          by dsimp [αmP, qm]; rw [SimpleGraph.prismAdjAlphaPos_def, hrad_α]; push_cast; ring]
        exact irrational_rat_add_rat_mul_sqrt (by norm_num) hsq_α
      have hdN_irr : Irrational (αmN - (-(n : ℝ))) := by
        rw [show αmN - (-(n : ℝ)) = (qm : ℝ) + (-1 / 2 : ℚ) * Real.sqrt (((2 * n - 1) ^ 2 + 4 : ℕ))
          by dsimp [αmN, qm]; rw [SimpleGraph.prismAdjAlphaNeg_def, hrad_α]; push_cast; ring]
        exact irrational_rat_add_rat_mul_sqrt (by norm_num) hsq_α
      obtain ⟨hdP, h1dP, h1mdP⟩ := ne_zero_one_add_sub_of_irrational hdP_irr
      obtain ⟨hdN, h1dN, h1mdN⟩ := ne_zero_one_add_sub_of_irrational hdN_irr
      obtain ⟨hw1, hw_eig, _⟩ := bipartiteSign_eig (n := n)
      let w : Fin n ⊕ Fin n → ℝ := Sum.elim (1 : Fin n → ℝ) (-1 : Fin n → ℝ)
      have hβP_act := activeEigenvalues_of_elim hM hβP_eig
        (not_sameCopy_diffPart_dot hnd (fun _ ↦ rfl) (fun _ ↦ rfl) (Or.inl rfl)
          hcβP h1cβP h1mcβP)
      have hβN_act := activeEigenvalues_of_elim hM hβN_eig
        (not_sameCopy_diffPart_dot hnd (fun _ ↦ rfl) (fun _ ↦ rfl) (Or.inl rfl)
          hcβN h1cβN h1mcβN)
      have hαP_eig : M *ᵥ Sum.elim w ((αmP - (-(n : ℝ))) • w) =
          αmP • Sum.elim w ((αmP - (-(n : ℝ))) • w) := by
        simpa [M, graphMatrix_adj] using G.adjMatrix_complementaryPrism_mulVec_prismAdjAlphaPos
          hw1 hw_eig
      have hαN_eig : M *ᵥ Sum.elim w ((αmN - (-(n : ℝ))) • w) =
          αmN • Sum.elim w ((αmN - (-(n : ℝ))) • w) := by
        simpa [M, graphMatrix_adj] using G.adjMatrix_complementaryPrism_mulVec_prismAdjAlphaNeg
          hw1 hw_eig
      have hαP_act := activeEigenvalues_of_elim hM hαP_eig
        (not_sameCopy_diffPart_dot hnd (fun _ ↦ rfl) (fun _ ↦ rfl) (Or.inr rfl) hdP h1dP h1mdP)
      have hαN_act := activeEigenvalues_of_elim hM hαN_eig
        (not_sameCopy_diffPart_dot hnd (fun _ ↦ rfl) (fun _ ↦ rfl) (Or.inr rfl) hdN h1dN h1mdN)
      have hsum : ((βP - αmP) + (βN - αmN)) / (βP - βN) = ((2 * n : ℚ) : ℝ) / Real.sqrt 5 := by
        dsimp [βP, βN, αmP, αmN]
        rw [SimpleGraph.prismAdjBetaPos_def, SimpleGraph.prismAdjBetaNeg_def,
          SimpleGraph.prismAdjAlphaPos_def, SimpleGraph.prismAdjAlphaNeg_def, hrad_β]
        push_cast; ring
      have hsum_irr := irrational_rat_div_of_irrational (q := (2 * n : ℚ))
        (by exact_mod_cast (by omega : 2 * n ≠ 0))
        (irrational_sqrt_natCast_iff.mpr not_isSquare_five)
      exact not_isPeriodicReal_of_sum_ratio_irrational hM hu_ne hβP_act hαP_act hβN_act hαN_act
        hβP_act hβN_act (ne_of_gt hβ_lt) (hsum ▸ hsum_irr) hper
    · push Not at hnd
      obtain ⟨copy, a, b, hxy_eq⟩ := hnd
      have hper' : IsPeriodicReal M (plusState (liftCopy copy (.inl a)) (liftCopy copy (.inr b))) :=
        by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hper; rwa [plusState_symm]]
      have hu_ne : plusState (liftCopy copy (.inl a : Fin n ⊕ Fin n)) (liftCopy copy (.inr b)) ≠
          0 := (isRealPureState_plusState ((liftCopy_injective copy).ne (by simp))).ne_zero
      let α0P := SimpleGraph.prismAdjAlphaPos 0
      have hβP_act := activeEigenvalues_of_elim_sameCopy hM copy a b hβP_eig hcβP (by simp)
      have hβN_act := activeEigenvalues_of_elim_sameCopy hM copy a b hβN_eig hcβN (by simp)
      obtain ⟨hu₀1, hu₀_eig, _⟩ := centeredUnit_inl_eig (by omega : 1 ≤ n) a
      let u₀ : Fin n ⊕ Fin n → ℝ := Sum.elim (centeredUnit a) 0
      have hα0_irr : Irrational α0P := by
        rw [show α0P = (-1 / 2 : ℚ) + (1 / 2 : ℚ) * Real.sqrt 5 by
          dsimp [α0P]; rw [SimpleGraph.prismAdjAlphaPos_def]; norm_num; ring]
        exact irrational_rat_add_rat_mul_sqrt (by norm_num) not_isSquare_five
      have hα0_eig : M *ᵥ Sum.elim u₀ ((α0P - (0 : ℝ)) • u₀) =
          α0P • Sum.elim u₀ ((α0P - (0 : ℝ)) • u₀) := by
        simpa [M, graphMatrix_adj] using G.adjMatrix_complementaryPrism_mulVec_prismAdjAlphaPos
          hu₀1 hu₀_eig
      have hα0_act := activeEigenvalues_of_elim_sameCopy hM copy a b hα0_eig
        (by simpa using hα0_irr.ne_rat 0)
        (by simpa [u₀] using centeredUnit_apply_self_ne_zero hn2 a)
      have hratio : (βP - α0P) / (βP - βN) = (n : ℝ) / Real.sqrt 5 := by
        dsimp [βP, βN, α0P]
        rw [SimpleGraph.prismAdjBetaPos_def, SimpleGraph.prismAdjBetaNeg_def,
          SimpleGraph.prismAdjAlphaPos_def, hrad_β, show (2 * (0 : ℝ) + 1) ^ 2 + 4 = 5 by norm_num]
        push_cast; ring
      refine not_isPeriodicReal_of_ratio_irrational hM hu_ne hβP_act hα0_act hβP_act hβN_act
        (ne_of_gt hβ_lt) (fun q hq ↦ ?_) hper'
      rw [hratio] at hq
      exact (irrational_rat_div_of_irrational (q := n) (by exact_mod_cast (by omega : n ≠ 0))
        (irrational_sqrt_natCast_iff.mpr not_isSquare_five)).ne_rat q (by simpa using hq)

end Theorem6t13

/-! ### 4. Signless Laplacian Plus PST (`n = 1` Remark L753 & Theorem L755) -/

section SignlessPlusPST

/-- **Remark L753 (`P_4` signless Laplacian plus PST)**: at time `π / √2`, `pathGraph 4` exhibits
signless Laplacian PST between `plusState 0 1` and `plusState 2 3`. -/
theorem pathGraph_four_plusPST_signless :
    HasRealPSTAt (graphMatrix (SimpleGraph.pathGraph 4) .signless)
      (plusState 0 1) (plusState 2 3) (Real.pi / Real.sqrt 2) := by
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, 1, -1]
  let Q := graphMatrix (SimpleGraph.pathGraph 4) .signless
  let L := graphMatrix (SimpleGraph.pathGraph 4) .lap
  have hQL : Q * D = D * L := by
    have hdeg (i : Fin 4) (S : Finset (Fin 4))
        (hS : ∀ j, (SimpleGraph.pathGraph 4).Adj i j ↔ j ∈ S) :
        (SimpleGraph.pathGraph 4).degree i = S.card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext j
      simp [SimpleGraph.mem_neighborFinset, hS]
    have h0 := hdeg 0 {1} (by decide); have h1 := hdeg 1 {0, 2} (by decide)
    have h2 := hdeg 2 {1, 3} (by decide); have h3 := hdeg 3 {2} (by decide)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, L, D, graphMatrix_signless, graphMatrix_lap, SimpleGraph.signlessLapMatrix_def,
        SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
        SimpleGraph.pathGraph_adj, Matrix.mul_apply, Fin.sum_univ_four, h0, h1, h2, h3]
  have hD01 : D *ᵥ pairState (0 : Fin 4) 1 = plusState 0 1 := by
    ext i; fin_cases i <;> simp [D, Matrix.mulVec_diagonal, plusState_apply]
  have hD23 : D *ᵥ pairState (2 : Fin 4) 3 = plusState 2 3 := by
    ext i; fin_cases i <;> simp [D, Matrix.mulVec_diagonal, plusState_apply]
  obtain ⟨_, _, _, hτ, γ, hγ, hwalk⟩ :=
    (hasRealPSTAt_def L (pairState 0 1) (pairState 2 3) (Real.pi / Real.sqrt 2)).mp
      pathGraph_four_pairPST_lap
  refine (hasRealPSTAt_def Q (plusState 0 1) (plusState 2 3) (Real.pi / Real.sqrt 2)).mpr
    ⟨isRealPureState_plusState (by decide), isRealPureState_plusState (by decide),
      linearIndependent_plusState_of_ne (by decide) (by decide) (by decide), hτ, γ, hγ, ?_⟩
  have hmap (z : Fin 4 → ℝ) : Complex.ofReal ∘ (D *ᵥ z) =
      D.map Complex.ofRealHom *ᵥ (Complex.ofReal ∘ z) := by ext i; simp [Matrix.mulVec, dotProduct]
  rw [← hD01, intertwine_matrixWalk_mulVec hQL (Real.pi / Real.sqrt 2) (pairState 0 1), hwalk,
    Matrix.mulVec_smul, ← hmap, hD23]

private lemma completeBipartite_one_complementaryPrism_hasPlusPST_signless
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 1)).Adj] :
    HasPlusPST (completeBipartiteGraph (Fin 1) (Fin 1)).complementaryPrism .signless := by
  let e := (SimpleGraph.complementaryPrismMap completeBipartite_symm_one_iso_top).trans
    SimpleGraph.topFinTwoComplementaryPrismIsoPathGraphFour
  exact (iso_hasPlusPST_iff e .signless).mpr ((hasPlusPST_def _ _).mpr
    ⟨0, 1, 2, 3, by decide, by decide,
      (hasRealPST_def _ _ _).mpr ⟨Real.pi / Real.sqrt 2, pathGraph_four_plusPST_signless⟩⟩)

/-- **Theorem L755**: for `n ≥ 2`, the complementary prism `K_{n,n} \overline{K_{n,n}}` admits no
signless Laplacian perfect plus state transfer. -/
theorem completeBipartite_symm_complementaryPrism_not_hasPlusPST_signless (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] (hn : 2 ≤ n) :
    ¬ HasPlusPST (completeBipartiteGraph (Fin n) (Fin n)).complementaryPrism .signless := by
  intro hpst; obtain ⟨x, y, _, _, hxy, _, hp⟩ := (hasPlusPST_def _ _).mp hpst
  let G := completeBipartiteGraph (Fin n) (Fin n)
  let M := graphMatrix G.complementaryPrism .signless
  have hM := graphMatrix_isHermitian G.complementaryPrism .signless
  have hper := hp.isPeriodicReal hM
  have hreg := completeBipartiteGraph_symm_isRegular n
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp [Fintype.card_sum, two_mul]
  let βP := SimpleGraph.prismSignlessBetaPos (2 * n) n
  let βN := SimpleGraph.prismSignlessBetaNeg (2 * n) n
  have hrad_β : ((2 * n : ℕ) : ℝ) - 1 - 2 * (n : ℝ) = -1 := by push_cast; ring
  have hcP : Irrational (βP - 2 * (n : ℝ) - 1) := by
    rw [show βP - 2 * (n : ℝ) - 1 = (-1 : ℚ) + (1 : ℚ) * Real.sqrt 2 by
      dsimp [βP]; rw [SimpleGraph.prismSignlessBetaPos_def, hrad_β,
        show (-1 : ℝ) ^ 2 + 1 = 2 by norm_num]; push_cast; ring]
    exact irrational_rat_add_rat_mul_sqrt (by norm_num) not_isSquare_two
  have hcN : Irrational (βN - 2 * (n : ℝ) - 1) := by
    rw [show βN - 2 * (n : ℝ) - 1 = (-1 : ℚ) + (-1 : ℚ) * Real.sqrt 2 by
      dsimp [βN]; rw [SimpleGraph.prismSignlessBetaNeg_def, hrad_β,
        show (-1 : ℝ) ^ 2 + 1 = 2 by norm_num]; push_cast; ring]
    exact irrational_rat_add_rat_mul_sqrt (by norm_num) not_isSquare_two
  obtain ⟨hcβP, h1cβP, h1mcβP⟩ := ne_zero_one_add_sub_of_irrational hcP
  obtain ⟨hcβN, h1cβN, h1mcβN⟩ := ne_zero_one_add_sub_of_irrational hcN
  have hβP_eig : M *ᵥ Sum.elim (1 : Fin n ⊕ Fin n → ℝ) ((βP - 2 * (n : ℝ) - 1) • 1) =
      βP • Sum.elim (1 : Fin n ⊕ Fin n → ℝ) ((βP - 2 * (n : ℝ) - 1) • 1) := by
    simpa [M, hcard, graphMatrix_signless] using
      hreg.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessBetaPos
  have hβN_eig : M *ᵥ Sum.elim (1 : Fin n ⊕ Fin n → ℝ) ((βN - 2 * (n : ℝ) - 1) • 1) =
      βN • Sum.elim (1 : Fin n ⊕ Fin n → ℝ) ((βN - 2 * (n : ℝ) - 1) • 1) := by
    simpa [M, hcard, graphMatrix_signless] using
      hreg.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessBetaNeg
  have hβ_lt : βN < βP := SimpleGraph.prismSignlessBetaNeg_lt_prismSignlessBetaPos (2 * n) n
  by_cases hnd : ∀ copy : Bool, ∀ a b : Fin n,
      ¬ ((x = liftCopy copy (.inl a) ∧ y = liftCopy copy (.inr b)) ∨
         (x = liftCopy copy (.inr b) ∧ y = liftCopy copy (.inl a)))
  · have hu_ne : plusState x y ≠ 0 := (isRealPureState_plusState hxy).ne_zero
    let α0P := SimpleGraph.prismSignlessAlphaPos (2 * n) 0
    let α0N := SimpleGraph.prismSignlessAlphaNeg (2 * n) 0
    have hr_eq : Real.sqrt ((((2 * n : ℕ) : ℝ) - 2 * (0 + 1)) ^ 2 + 4) =
        2 * Real.sqrt (((n - 1 : ℕ) : ℝ) ^ 2 + 1) := by
      rw [show (((2 * n : ℕ) : ℝ) - 2 * (0 + 1)) ^ 2 + 4 =
          2 ^ 2 * (((n - 1 : ℕ) : ℝ) ^ 2 + 1) by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hsq_α : ¬ IsSquare ((n - 1) ^ 2 + 1) := not_isSquare_sq_add_one (by omega : 1 ≤ n - 1)
    let qm : ℚ := (n : ℤ) - 1
    have hdP_irr : Irrational (α0P - 1) := by
      rw [show α0P - 1 = (qm : ℝ) + (1 : ℚ) * Real.sqrt (((n - 1) ^ 2 + 1 : ℕ)) by
        dsimp [α0P, qm]; rw [SimpleGraph.prismSignlessAlphaPos_def, hr_eq]; push_cast; ring]
      exact irrational_rat_add_rat_mul_sqrt (by norm_num) hsq_α
    have hdN_irr : Irrational (α0N - 1) := by
      rw [show α0N - 1 = (qm : ℝ) + (-1 : ℚ) * Real.sqrt (((n - 1) ^ 2 + 1 : ℕ)) by
        dsimp [α0N, qm]; rw [SimpleGraph.prismSignlessAlphaNeg_def, hr_eq]; push_cast; ring]
      exact irrational_rat_add_rat_mul_sqrt (by norm_num) hsq_α
    obtain ⟨hdP, h1dP, h1mdP⟩ := ne_zero_one_add_sub_of_irrational hdP_irr
    obtain ⟨hdN, h1dN, h1mdN⟩ := ne_zero_one_add_sub_of_irrational hdN_irr
    obtain ⟨hw1, _, hw_eig⟩ := bipartiteSign_eig (n := n)
    let w : Fin n ⊕ Fin n → ℝ := Sum.elim (1 : Fin n → ℝ) (-1 : Fin n → ℝ)
    have hβP_act := activeEigenvalues_of_elim hM hβP_eig
      (not_sameCopy_diffPart_dot hnd (fun _ ↦ rfl) (fun _ ↦ rfl) (Or.inl rfl) hcβP h1cβP h1mcβP)
    have hβN_act := activeEigenvalues_of_elim hM hβN_eig
      (not_sameCopy_diffPart_dot hnd (fun _ ↦ rfl) (fun _ ↦ rfl) (Or.inl rfl) hcβN h1cβN h1mcβN)
    have hαP_eig : M *ᵥ Sum.elim w ((α0P - 1) • w) = α0P • Sum.elim w ((α0P - 1) • w) := by
      simpa [M, hcard, graphMatrix_signless] using
        G.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaPos hw1 hw_eig
    have hαN_eig : M *ᵥ Sum.elim w ((α0N - 1) • w) = α0N • Sum.elim w ((α0N - 1) • w) := by
      simpa [M, hcard, graphMatrix_signless] using
        G.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaNeg hw1 hw_eig
    have hαP_act := activeEigenvalues_of_elim hM hαP_eig
      (not_sameCopy_diffPart_dot hnd (fun _ ↦ rfl) (fun _ ↦ rfl) (Or.inr rfl) hdP h1dP h1mdP)
    have hαN_act := activeEigenvalues_of_elim hM hαN_eig
      (not_sameCopy_diffPart_dot hnd (fun _ ↦ rfl) (fun _ ↦ rfl) (Or.inr rfl) hdN h1dN h1mdN)
    have hsum : ((βP - α0P) + (βN - α0N)) / (βP - βN) = (n : ℝ) / Real.sqrt 2 := by
      dsimp [βP, βN, α0P, α0N]
      rw [SimpleGraph.prismSignlessBetaPos_def, SimpleGraph.prismSignlessBetaNeg_def,
        SimpleGraph.prismSignlessAlphaPos_def, SimpleGraph.prismSignlessAlphaNeg_def, hrad_β,
        show (-1 : ℝ) ^ 2 + 1 = 2 by norm_num]
      push_cast; ring
    have hsum_irr := irrational_rat_div_of_irrational (q := (n : ℚ))
      (by exact_mod_cast (by omega : n ≠ 0)) irrational_sqrt_two
    exact not_isPeriodicReal_of_sum_ratio_irrational hM hu_ne hβP_act hαP_act hβN_act hαN_act
      hβP_act hβN_act (ne_of_gt hβ_lt) (hsum ▸ hsum_irr) hper
  · push Not at hnd
    obtain ⟨copy, a, b, hxy_eq⟩ := hnd
    have hper' : IsPeriodicReal M (plusState (liftCopy copy (.inl a)) (liftCopy copy (.inr b))) :=
      by rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hper; rwa [plusState_symm]]
    have hu_ne : plusState (liftCopy copy (.inl a : Fin n ⊕ Fin n)) (liftCopy copy (.inr b)) ≠
        0 := (isRealPureState_plusState ((liftCopy_injective copy).ne (by simp))).ne_zero
    let αnP := SimpleGraph.prismSignlessAlphaPos (2 * n) n
    have hβP_act := activeEigenvalues_of_elim_sameCopy hM copy a b hβP_eig hcβP (by simp)
    have hβN_act := activeEigenvalues_of_elim_sameCopy hM copy a b hβN_eig hcβN (by simp)
    obtain ⟨hu₀1, _, hu₀_eig⟩ := centeredUnit_inl_eig (by omega : 1 ≤ n) a
    let u₀ : Fin n ⊕ Fin n → ℝ := Sum.elim (centeredUnit a) 0
    have hrad_n : (((2 * n : ℕ) : ℝ) - 2 * ((n : ℝ) + 1)) ^ 2 + 4 = 8 := by push_cast; ring
    have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hcαn_irr : Irrational (αnP - ((n : ℝ) + 1)) := by
      rw [show αnP - ((n : ℝ) + 1) = (-1 : ℚ) + (1 : ℚ) * Real.sqrt 2 by
        dsimp [αnP]; rw [SimpleGraph.prismSignlessAlphaPos_def, hrad_n, hs8]; push_cast; ring]
      exact irrational_rat_add_rat_mul_sqrt (by norm_num) not_isSquare_two
    have hαn_eig : M *ᵥ Sum.elim u₀ ((αnP - ((n : ℝ) + 1)) • u₀) =
        αnP • Sum.elim u₀ ((αnP - ((n : ℝ) + 1)) • u₀) := by
      simpa [M, hcard, graphMatrix_signless] using
        G.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaPos hu₀1 hu₀_eig
    have hαn_act := activeEigenvalues_of_elim_sameCopy hM copy a b hαn_eig
      (ne_zero_one_add_sub_of_irrational hcαn_irr).1
      (by simpa [u₀] using centeredUnit_apply_self_ne_zero hn a)
    have hratio : (βP - αnP) / (βP - βN) = ((n : ℚ) / 2 : ℚ) / Real.sqrt 2 := by
      dsimp [βP, βN, αnP]
      rw [SimpleGraph.prismSignlessBetaPos_def, SimpleGraph.prismSignlessBetaNeg_def,
        SimpleGraph.prismSignlessAlphaPos_def, hrad_n, hs8, hrad_β,
        show (-1 : ℝ) ^ 2 + 1 = 2 by norm_num]
      push_cast; ring
    refine not_isPeriodicReal_of_ratio_irrational hM hu_ne hβP_act hαn_act hβP_act hβN_act
      (ne_of_gt hβ_lt) (fun q hq ↦ ?_) hper'
    rw [hratio] at hq
    exact (irrational_rat_div_of_irrational (q := (n : ℚ) / 2)
      (div_ne_zero (by exact_mod_cast (by omega : n ≠ 0)) (by norm_num))
      irrational_sqrt_two).ne_rat q hq

/-- **Remark L753 & Theorem L755 (combined characterization)**:
`K_{n,n} \overline{K_{n,n}}` admits signless Laplacian perfect plus state transfer iff `n = 1`. -/
theorem completeBipartite_symm_complementaryPrism_hasPlusPST_signless_iff (n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin n) (Fin n)).Adj] :
    HasPlusPST (completeBipartiteGraph (Fin n) (Fin n)).complementaryPrism .signless ↔ n = 1 := by
  constructor
  · intro hpst
    rcases n with _ | _ | k
    · obtain ⟨x, _, _, _, _, _, _⟩ := (hasPlusPST_def _ _).mp hpst
      rcases x with (a | b) | (a | b) <;> exact Fin.elim0 ‹Fin 0›
    · rfl
    · exact absurd hpst
        (completeBipartite_symm_complementaryPrism_not_hasPlusPST_signless (k + 2) (by omega))
  · rintro rfl
    exact completeBipartite_one_complementaryPrism_hasPlusPST_signless

end SignlessPlusPST

end Papers.arxiv_2609_12725
