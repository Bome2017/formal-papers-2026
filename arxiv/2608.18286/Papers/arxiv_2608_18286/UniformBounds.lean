module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Nik Stopar,
   Wolfgang Trutschnig, "How far are $d$-dimensional copulas with uniform $(d-1)$-marginals from
   (total) independence?", arXiv:2608.18286, https://arxiv.org/abs/2608.18286, DOI:
   https://doi.org/10.1016/j.spl.2026.110948. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18286.PointwiseBounds

/-!
# Proper Quasi-Copula Bounds and Extremal Uniform Distance `Δ_{d_∞} = 2^{-d}`

This module formalizes Lemma 3.6 and Theorem 3.7 (`\label{thm:maindinf}`) of Kokol Bukovšek,
Stopar, and Trutschnig (`arXiv:2608.18286`) on the canonical carrier
`ProbabilityTheory.MultivariateCopula d`:

* Exact negative hyperrectangle volume $\mu_{S_d}(B) = \mu_{T_d}(B) = -3^{-(d-1)} < 0$ on
  $B = [1/3, 2/3]^3 \times [0, 1/3]^{d-3}$ for every $d \ge 3$, proving that the pointwise
  bounds $S_d$ and $T_d$ fail to be copulas (`Lemma 3.6`).
* Exact formula $\Delta_{d_\infty} = 2^{-d}$ and attainment for every $d = m + 1 \ge 2$
  (`Theorem 3.7`, `\label{thm:maindinf}`).

## Main declarations

* `Papers.arxiv_2608_18286.counterexampleRectLower`,
  `Papers.arxiv_2608_18286.counterexampleRectUpper`,
  `Papers.arxiv_2608_18286.counterexampleRectLower_le_upper`: corners of the test box
  $B = [1/3, 2/3]^3 \times [0, 1/3]^{d-3}$.
* `Papers.arxiv_2608_18286.hyperrectVol_lowerSubmarginalBound_eq`,
  `Papers.arxiv_2608_18286.hyperrectVol_upperSubmarginalBound_eq`,
  `Papers.arxiv_2608_18286.not_isMultivariateCopula_lowerSubmarginalBound`,
  `Papers.arxiv_2608_18286.not_isMultivariateCopula_upperSubmarginalBound`: negative box volume
  and failure of the copula property for $d \ge 3$.
* `Papers.arxiv_2608_18286.supUniformDistIndep_eq`,
  `Papers.arxiv_2608_18286.exists_uniformDist_indep_eq_supUniformDistIndep`: exact supremum
  uniform distance $\Delta_{d_\infty} = 2^{-d}$ and attainment for $d \ge 2$.

## Source correspondence

* Section 3 (unlabelled Lemma after `\label{prop:dinf}` and `\label{thm:maindinf}` in
  `manuscript.tex`, lines 436–494).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2608_18286

/-! ### 1. Counterexample Hyperrectangle (`d ≥ 3`) for `S_d` and `T_d` -/

/-- Lower corner $(1/3, 1/3, 1/3, 0, \dots, 0)$ of the test hyperrectangle
$B = [1/3, 2/3]^3 \times [0, 1/3]^{d-3}$. -/
def counterexampleRectLower (d : ℕ) : Fin d → unitInterval :=
  fun j ↦ if (j : ℕ) < 3 then ⟨1 / 3, by norm_num, by norm_num⟩ else 0

/-- Upper corner $(2/3, 2/3, 2/3, 1/3, \dots, 1/3)$ of the test hyperrectangle
$B = [1/3, 2/3]^3 \times [0, 1/3]^{d-3}$. -/
def counterexampleRectUpper (d : ℕ) : Fin d → unitInterval :=
  fun j ↦ if (j : ℕ) < 3 then ⟨2 / 3, by norm_num, by norm_num⟩
    else ⟨1 / 3, by norm_num, by norm_num⟩

/-- Coordinatewise order `counterexampleRectLower d ≤ counterexampleRectUpper d`. -/
theorem counterexampleRectLower_le_upper (d : ℕ) :
    counterexampleRectLower d ≤ counterexampleRectUpper d := by
  intro j; by_cases hj : (j : ℕ) < 3
  · simp only [counterexampleRectLower, counterexampleRectUpper, hj, ↓reduceIte]; norm_num
  · simp only [counterexampleRectLower, counterexampleRectUpper, hj, ↓reduceIte]
    exact unitInterval.nonneg _

private def restrictFirstThree {d : ℕ} (hd : 3 ≤ d) (v : Fin d → unitInterval) :
    Fin 3 → unitInterval :=
  fun i ↦ v (Fin.castLE hd i)

private def boolParity (b : Bool) (n : ℕ) : Prop :=
  if b then Even n else Odd n

private instance instDecidableBoolParity (b : Bool) : DecidablePred (boolParity b) :=
  fun n ↦ by cases b <;> dsimp [boolParity] <;> infer_instance

private lemma boolParity_add_one (b : Bool) (n : ℕ) :
    boolParity b (n + 1) ↔ ¬ boolParity b n := by
  cases b <;> simp [boolParity, Nat.even_add_one, Nat.odd_add_one, Nat.not_even_iff_odd]

private lemma symmDiff_singleton_of_mem {α : Type*} [DecidableEq α] (s : Finset α) {x : α}
    (hx : x ∈ s) : symmDiff s {x} = s.erase x := by
  ext i; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩⟩
  rcases h with ⟨h1, h2⟩ | ⟨rfl, h2⟩; · exact ⟨h2, h1⟩
  · exact absurd hx h2

private lemma symmDiff_singleton_of_notMem {α : Type*} [DecidableEq α] (s : Finset α) {x : α}
    (hx : x ∉ s) : symmDiff s {x} = insert x s := by
  ext i; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨h1, _⟩ | ⟨rfl, _⟩; · exact Or.inr h1
    · exact Or.inl rfl
  · rcases h with rfl | h1; · exact Or.inr ⟨rfl, hx⟩
    · exact Or.inl ⟨h1, fun h ↦ hx (h ▸ h1)⟩

private lemma boolParity_symmDiff_singleton_iff {α : Type*} [DecidableEq α]
    (b : Bool) (s : Finset α) (x : α) :
    boolParity b (symmDiff s {x}).card ↔ ¬ boolParity b s.card := by
  by_cases hx : x ∈ s
  · rw [symmDiff_singleton_of_mem s hx, ← Finset.card_erase_add_one hx, boolParity_add_one]
    exact not_not.symm
  · rw [symmDiff_singleton_of_notMem s hx, Finset.card_insert_of_notMem hx, boolParity_add_one]

private lemma subsetComplementProd_symmDiff_zero_le {v₃ : Fin 3 → unitInterval}
    (hv₃ : ∀ i : Fin 3, (v₃ i : ℝ) = 1 / 3 ∨ (v₃ i : ℝ) = 2 / 3) (J₀ : Finset (Fin 3)) :
    subsetComplementProd v₃ (symmDiff J₀ {0}) ≤ 2 * subsetComplementProd v₃ J₀ := by
  rw [subsetComplementProd_def, subsetComplementProd_def]
  have hsplit (K : Finset (Fin 3)) :
      (∏ i ∈ K, (1 - (v₃ i : ℝ))) * ∏ i ∈ Finset.univ \ K, (v₃ i : ℝ) =
        (if (0 : Fin 3) ∈ K then 1 - (v₃ 0 : ℝ) else (v₃ 0 : ℝ)) *
          ((∏ i ∈ K.erase 0, (1 - (v₃ i : ℝ))) *
            ∏ i ∈ (Finset.univ \ K).erase 0, (v₃ i : ℝ)) := by
    by_cases h0 : (0 : Fin 3) ∈ K
    · have h0_not : (0 : Fin 3) ∉ Finset.univ \ K := by simp [h0]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h0).elim), ← Finset.mul_prod_erase K _ h0,
        Finset.erase_eq_of_notMem h0_not]; ring
    · have h0_mem : (0 : Fin 3) ∈ Finset.univ \ K := by simp [h0]
      rw [ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim), Finset.erase_eq_of_notMem h0,
        ← Finset.mul_prod_erase (Finset.univ \ K) _ h0_mem]; ring
  have her1 : (symmDiff J₀ {0}).erase 0 = J₀.erase 0 := by
    by_cases h0 : (0 : Fin 3) ∈ J₀
    · rw [symmDiff_singleton_of_mem J₀ h0]; simp
    · rw [symmDiff_singleton_of_notMem J₀ h0, Finset.erase_insert h0, Finset.erase_eq_of_notMem h0]
  have her2 : (Finset.univ \ symmDiff J₀ {0}).erase 0 = (Finset.univ \ J₀).erase 0 := by
    ext i; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_symmDiff, Finset.mem_singleton]
    tauto
  rw [hsplit (symmDiff J₀ {0}), hsplit J₀, her1, her2]
  have htail_nonneg :
      0 ≤ (∏ i ∈ J₀.erase 0, (1 - (v₃ i : ℝ))) *
        ∏ i ∈ (Finset.univ \ J₀).erase 0, (v₃ i : ℝ) :=
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ unitInterval.one_sub_nonneg (v₃ i))
      (Finset.prod_nonneg fun i _ ↦ unitInterval.nonneg (v₃ i))
  have hhead :
      (if (0 : Fin 3) ∈ symmDiff J₀ {0} then 1 - (v₃ 0 : ℝ) else (v₃ 0 : ℝ)) ≤
        2 * (if (0 : Fin 3) ∈ J₀ then 1 - (v₃ 0 : ℝ) else (v₃ 0 : ℝ)) := by
    split_ifs with h1 h2 h2
    · linarith [unitInterval.one_sub_nonneg (v₃ 0)]
    · rcases hv₃ 0 with h13 | h23 <;> linarith
    · rcases hv₃ 0 with h13 | h23 <;> linarith
    · exfalso; simp only [Finset.mem_symmDiff, Finset.mem_singleton] at h1; tauto
  exact (mul_le_mul_of_nonneg_right hhead htail_nonneg).trans_eq (by ring)

private lemma split_first_three_finset {d : ℕ} (hd : 3 ≤ d) (J : Finset (Fin d)) :
    Disjoint ((Finset.univ.filter fun i : Fin 3 ↦ Fin.castLE hd i ∈ J).map (Fin.castLEEmb hd))
      (J.filter fun j : Fin d ↦ 3 ≤ (j : ℕ)) ∧
    J = (Finset.univ.filter fun i : Fin 3 ↦ Fin.castLE hd i ∈ J).map (Fin.castLEEmb hd) ∪
      (J.filter fun j : Fin d ↦ 3 ≤ (j : ℕ)) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]; intro j hj1 hj2
    rcases Finset.mem_map.mp hj1 with ⟨i, _, rfl⟩
    have h3 := (Finset.mem_filter.mp hj2).2; simp at h3; omega
  · ext j; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    refine ⟨fun hj ↦ ?_, ?_⟩
    · by_cases h3 : (j : ℕ) < 3
      · exact Or.inl ⟨⟨j, h3⟩, hj, rfl⟩
      · exact Or.inr ⟨hj, by omega⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨hj, _⟩) <;> assumption

private lemma subsetComplementProd_tail_third {d : ℕ} (hd : 3 ≤ d)
    {v : Fin d → unitInterval} (hv : ∀ j : Fin d, 3 ≤ (j : ℕ) → (v j : ℝ) = 1 / 3)
    (J : Finset (Fin d)) :
    subsetComplementProd v J =
      subsetComplementProd (restrictFirstThree hd v)
        (Finset.univ.filter fun i : Fin 3 ↦ Fin.castLE hd i ∈ J) *
      ((2 : ℝ) ^ (J.filter fun j : Fin d ↦ 3 ≤ (j : ℕ)).card *
        (1 / 3 : ℝ) ^ (d - 3)) := by
  let emb : Fin 3 ↪ Fin d := Fin.castLEEmb hd
  let J₀ : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦ emb i ∈ J
  let J_tail : Finset (Fin d) := J.filter fun j : Fin d ↦ 3 ≤ (j : ℕ)
  let tail : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ 3 ≤ (j : ℕ)
  obtain ⟨hdisj_emb, hunion_J⟩ := split_first_three_finset hd J
  have htail_card : tail.card = d - 3 := by
    have hcomp : Finset.univ \ tail = Finset.univ.map emb := by
      ext j; simp only [tail, emb, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
        not_le, Finset.mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ tail)
    rw [hcomp, Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.card_univ,
      Fintype.card_fin] at hsum; omega
  have hJc_split :
      (∏ j ∈ Finset.univ \ J, (v j : ℝ)) =
        (∏ i ∈ Finset.univ \ J₀, (restrictFirstThree hd v i : ℝ)) *
          (∏ j ∈ tail \ J_tail, (v j : ℝ)) := by
    have hdisj : Disjoint ((Finset.univ \ J₀).map emb) (tail \ J_tail) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rcases Finset.mem_map.mp hj1 with ⟨i, _, rfl⟩
      have h3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj2).1).2; simp [emb] at h3; omega
    have hunion : Finset.univ \ J = (Finset.univ \ J₀).map emb ∪ (tail \ J_tail) := by
      ext j; simp only [J₀, J_tail, tail, emb, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_map, Finset.mem_filter, Fin.castLEEmb_apply]
      refine ⟨fun hj ↦ ?_, ?_⟩
      · by_cases h3 : (j : ℕ) < 3
        · exact Or.inl ⟨⟨j, h3⟩, hj, rfl⟩
        · exact Or.inr ⟨by omega, fun hmem ↦ hj hmem.1⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨_, hnot⟩)
        · exact hi
        · exact fun hj ↦ hnot ⟨hj, by omega⟩
    rw [hunion, Finset.prod_union hdisj, Finset.prod_map]; rfl
  have hJ_tail_prod : (∏ j ∈ J_tail, (1 - (v j : ℝ))) = (2 / 3 : ℝ) ^ J_tail.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj ↦ by rw [hv j (Finset.mem_filter.mp hj).2]; norm_num
  have hJc_tail_prod :
      (∏ j ∈ tail \ J_tail, (v j : ℝ)) = (1 / 3 : ℝ) ^ (tail \ J_tail).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj ↦ hv j (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
  have hJ_tail_sub : J_tail ⊆ tail := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
  have hcard_sdiff : (tail \ J_tail).card = (d - 3) - J_tail.card := by
    rw [Finset.card_sdiff_of_subset hJ_tail_sub, htail_card]
  have hJ_tail_le : J_tail.card ≤ d - 3 := by
    rw [← htail_card]; exact Finset.card_le_card hJ_tail_sub
  rw [subsetComplementProd_def, hJc_split]
  conv_lhs => rw [hunion_J, Finset.prod_union hdisj_emb, Finset.prod_map]
  rw [hJ_tail_prod, hJc_tail_prod, hcard_sdiff, subsetComplementProd_def]
  have hpow :
      (2 / 3 : ℝ) ^ J_tail.card * (1 / 3 : ℝ) ^ ((d - 3) - J_tail.card) =
        (2 : ℝ) ^ J_tail.card * (1 / 3 : ℝ) ^ (d - 3) := by
    rw [div_pow, one_div_pow, one_div_pow]
    have hsplit_pow :
        (3 : ℝ) ^ (d - 3) = (3 : ℝ) ^ J_tail.card * (3 : ℝ) ^ ((d - 3) - J_tail.card) := by
      rw [← pow_add, Nat.add_sub_of_le hJ_tail_le]
    rw [hsplit_pow]; field_simp
  calc ((∏ i ∈ J₀, (1 - (restrictFirstThree hd v i : ℝ))) * (2 / 3 : ℝ) ^ J_tail.card) *
        ((∏ i ∈ Finset.univ \ J₀, (restrictFirstThree hd v i : ℝ)) *
          (1 / 3 : ℝ) ^ ((d - 3) - J_tail.card))
      = ((∏ i ∈ J₀, (1 - (restrictFirstThree hd v i : ℝ))) *
          (∏ i ∈ Finset.univ \ J₀, (restrictFirstThree hd v i : ℝ))) *
          ((2 / 3 : ℝ) ^ J_tail.card * (1 / 3 : ℝ) ^ ((d - 3) - J_tail.card)) := by ring
    _ = _ := by rw [hpow]; dsimp only [J₀, J_tail]; rfl

private lemma inf_boolParity_tail_third {d : ℕ} (hd : 3 ≤ d) (b : Bool)
    {v : Fin d → unitInterval} (hv : ∀ j : Fin d, 3 ≤ (j : ℕ) → (v j : ℝ) = 1 / 3)
    (hv₃ : ∀ i : Fin 3, (restrictFirstThree hd v i : ℝ) = 1 / 3 ∨
      (restrictFirstThree hd v i : ℝ) = 2 / 3)
    (hne_d : (Finset.univ.powerset.filter
      (fun J : Finset (Fin d) ↦ boolParity b J.card)).Nonempty)
    (hne_3 : (Finset.univ.powerset.filter
      (fun J₀ : Finset (Fin 3) ↦ boolParity b J₀.card)).Nonempty) :
    (Finset.univ.powerset.filter (fun J : Finset (Fin d) ↦ boolParity b J.card)).inf'
      hne_d (subsetComplementProd v) =
    (1 / 3 : ℝ) ^ (d - 3) *
      (Finset.univ.powerset.filter (fun J₀ : Finset (Fin 3) ↦ boolParity b J₀.card)).inf'
        hne_3 (subsetComplementProd (restrictFirstThree hd v)) := by
  let emb : Fin 3 ↪ Fin d := Fin.castLEEmb hd
  refine le_antisymm ?_ ?_
  · have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (d - 3) := by positivity
    suffices h :
        (3 : ℝ) ^ (d - 3) *
          (Finset.univ.powerset.filter (fun J : Finset (Fin d) ↦ boolParity b J.card)).inf'
            hne_d (subsetComplementProd v) ≤
        (Finset.univ.powerset.filter (fun J₀ : Finset (Fin 3) ↦ boolParity b J₀.card)).inf'
          hne_3 (subsetComplementProd (restrictFirstThree hd v)) by
      have hmul := mul_le_mul_of_nonneg_left h hpos.le
      have hcancel :
          (1 / 3 : ℝ) ^ (d - 3) * ((3 : ℝ) ^ (d - 3) *
            (Finset.univ.powerset.filter (fun J : Finset (Fin d) ↦ boolParity b J.card)).inf'
              hne_d (subsetComplementProd v)) =
          (Finset.univ.powerset.filter (fun J : Finset (Fin d) ↦ boolParity b J.card)).inf'
            hne_d (subsetComplementProd v) := by
        rw [← mul_assoc, one_div_pow, one_div_mul_cancel (by positivity), one_mul]
      linarith
    refine (Finset.le_inf'_iff hne_3
      (subsetComplementProd (restrictFirstThree hd v))).mpr fun J₀ hJ₀ ↦ ?_
    have hmem : J₀.map emb ∈
        Finset.univ.powerset.filter (fun J : Finset (Fin d) ↦ boolParity b J.card) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        by simpa using (Finset.mem_filter.mp hJ₀).2⟩
    have hle := Finset.inf'_le (f := subsetComplementProd v) hmem
    have heq := subsetComplementProd_tail_third hd hv (J₀.map emb)
    have hfilt1 : (Finset.univ.filter fun i : Fin 3 ↦ Fin.castLE hd i ∈ J₀.map emb) = J₀ := by
      ext i; simp [emb]
    have hfilt2 : ((J₀.map emb).filter fun j : Fin d ↦ 3 ≤ (j : ℕ)) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_map, emb, Fin.castLEEmb_apply,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨i, _, rfl⟩; simp
    rw [hfilt1, hfilt2, Finset.card_empty, pow_zero, one_mul] at heq
    have hmul_le := mul_le_mul_of_nonneg_left (hle.trans_eq heq)
      (by positivity : 0 ≤ (3 : ℝ) ^ (d - 3))
    have hcancel_rhs :
        (3 : ℝ) ^ (d - 3) *
          (subsetComplementProd (restrictFirstThree hd v) J₀ * (1 / 3 : ℝ) ^ (d - 3)) =
        subsetComplementProd (restrictFirstThree hd v) J₀ := by
      rw [one_div_pow, mul_comm (subsetComplementProd (restrictFirstThree hd v) J₀), ← mul_assoc,
        mul_one_div_cancel (by positivity), one_mul]
    linarith
  · refine (Finset.le_inf'_iff _ _).mpr fun J hJ ↦ ?_
    have hJ_p : boolParity b J.card := (Finset.mem_filter.mp hJ).2
    let J₀ : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦ Fin.castLE hd i ∈ J
    let J_tail : Finset (Fin d) := J.filter fun j : Fin d ↦ 3 ≤ (j : ℕ)
    obtain ⟨hdisj, hunion⟩ := split_first_three_finset hd J
    have hcard_eq : J.card = J₀.card + J_tail.card := by
      calc J.card = _ := congrArg Finset.card hunion
        _ = J₀.card + J_tail.card := by rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
    have hpar_split : boolParity b (J₀.card + J_tail.card) ↔
        (boolParity b J₀.card ↔ Even J_tail.card) := by
      induction J_tail.card with
      | zero => simp [boolParity]
      | succ n ih =>
        rw [← Nat.add_assoc, boolParity_add_one, ih, Nat.even_add_one]; tauto
    have hprod_eq :
        subsetComplementProd v J =
          subsetComplementProd (restrictFirstThree hd v) J₀ *
            ((2 : ℝ) ^ J_tail.card * (1 / 3 : ℝ) ^ (d - 3)) :=
      subsetComplementProd_tail_third hd hv J
    rw [hprod_eq]
    have hw_nonneg := subsetComplementProd_nonneg (restrictFirstThree hd v) J₀
    rcases Nat.even_or_odd J_tail.card with htev | htod
    · have hJ₀_p : boolParity b J₀.card := (hpar_split.mp (hcard_eq ▸ hJ_p)).mpr htev
      have hinf_le := Finset.inf'_le (f := subsetComplementProd (restrictFirstThree hd v))
        (by simp [hJ₀_p] : J₀ ∈
          Finset.univ.powerset.filter (fun J₀ : Finset (Fin 3) ↦ boolParity b J₀.card))
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ J_tail.card := one_le_pow₀ (by norm_num)
      have h1 := mul_le_mul_of_nonneg_left hinf_le (by positivity : 0 ≤ (1 / 3 : ℝ) ^ (d - 3))
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_ge hw_nonneg) (by positivity : 0 ≤ (1 / 3 : ℝ) ^ (d - 3))
      linarith [mul_comm ((1 / 3 : ℝ) ^ (d - 3))
        (subsetComplementProd (restrictFirstThree hd v) J₀)]
    · have hJ₀_not_p : ¬ boolParity b J₀.card := fun hp ↦
        (Nat.not_even_iff_odd.mpr htod) ((hpar_split.mp (hcard_eq ▸ hJ_p)).mp hp)
      have hJ₀'_p : boolParity b (symmDiff J₀ {0}).card :=
        (boolParity_symmDiff_singleton_iff b J₀ 0).mpr hJ₀_not_p
      have hinf_le := Finset.inf'_le (f := subsetComplementProd (restrictFirstThree hd v))
        (by simp [hJ₀'_p] : symmDiff J₀ {0} ∈
          Finset.univ.powerset.filter (fun J₀ : Finset (Fin 3) ↦ boolParity b J₀.card))
      have hflip := subsetComplementProd_symmDiff_zero_le hv₃ J₀
      rcases htod with ⟨r, hr⟩
      have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ J_tail.card := by
        rw [hr, pow_succ']; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 2 * r)]
      have h1 := mul_le_mul_of_nonneg_left (hinf_le.trans hflip)
        (by positivity : 0 ≤ (1 / 3 : ℝ) ^ (d - 3))
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_ge hw_nonneg) (by positivity : 0 ≤ (1 / 3 : ℝ) ^ (d - 3))
      linarith [mul_comm ((1 / 3 : ℝ) ^ (d - 3))
        (2 * subsetComplementProd (restrictFirstThree hd v) J₀)]

private lemma indep_tail_third {d : ℕ} (hd : 3 ≤ d)
    {v : Fin d → unitInterval} (hv : ∀ j : Fin d, 3 ≤ (j : ℕ) → (v j : ℝ) = 1 / 3) :
    MultivariateCopula.indep d v =
      (1 / 3 : ℝ) ^ (d - 3) * MultivariateCopula.indep 3 (restrictFirstThree hd v) := by
  have h0 : subsetComplementProd v ∅ = MultivariateCopula.indep d v := by
    simp [subsetComplementProd_def, MultivariateCopula.indep_apply]
  have h0' : subsetComplementProd (restrictFirstThree hd v) ∅ =
      MultivariateCopula.indep 3 (restrictFirstThree hd v) := by
    simp [subsetComplementProd_def, MultivariateCopula.indep_apply]
  have h := subsetComplementProd_tail_third hd hv ∅
  have hf1 : (Finset.univ.filter fun i : Fin 3 ↦ Fin.castLE hd i ∈ (∅ : Finset (Fin d))) = ∅ := by
    ext i; simp
  have hf2 : ((∅ : Finset (Fin d)).filter fun j : Fin d ↦ 3 ≤ (j : ℕ)) = ∅ := by ext j; simp
  rw [hf1, hf2, Finset.card_empty, pow_zero, one_mul] at h
  rw [← h0, ← h0', h]; ring

private lemma subsetComplementProd3_eq (v₃ : Fin 3 → unitInterval) (J₀ : Finset (Fin 3)) :
    subsetComplementProd v₃ J₀ =
      (if (0 : Fin 3) ∈ J₀ then 1 - (v₃ 0 : ℝ) else (v₃ 0 : ℝ)) *
        (if (1 : Fin 3) ∈ J₀ then 1 - (v₃ 1 : ℝ) else (v₃ 1 : ℝ)) *
          (if (2 : Fin 3) ∈ J₀ then 1 - (v₃ 2 : ℝ) else (v₃ 2 : ℝ)) := by
  classical
  have hprod :
      (∏ i : Fin 3, if i ∈ J₀ then 1 - (v₃ i : ℝ) else (v₃ i : ℝ)) =
        subsetComplementProd v₃ J₀ := by
    rw [Finset.prod_ite, subsetComplementProd_def]
    congr 1; · congr 1; ext i; simp
    · congr 1; ext i; simp
  rw [← hprod, Fin.prod_univ_three]

private lemma inf_four_finset3 {s : Finset (Finset (Fin 3))} {hs : s.Nonempty}
    (a b c d : Finset (Fin 3)) (heq : s = {a, b, c, d}) (f : Finset (Fin 3) → ℝ) :
    s.inf' hs f = min (min (f a) (f b)) (min (f c) (f d)) := by
  refine le_antisymm ?_ ?_
  · simp only [le_min_iff]
    exact ⟨⟨Finset.inf'_le _ (by simp [heq]), Finset.inf'_le _ (by simp [heq])⟩,
      ⟨Finset.inf'_le _ (by simp [heq]), Finset.inf'_le _ (by simp [heq])⟩⟩
  · refine (Finset.le_inf'_iff _ _).mpr fun J hJ ↦ ?_
    rw [heq] at hJ; simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl | rfl | rfl <;>
      simp only [min_le_iff, le_rfl, true_or, or_true]

private lemma sum_univ_finset_fin3 (f : Finset (Fin 3) → ℝ) :
    ∑ S : Finset (Fin 3), f S =
      f ∅ + f {0} + f {1} + f {2} + f {0, 1} + f {0, 2} + f {1, 2} + f {0, 1, 2} := by
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  rw [huniv]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

private lemma hyperrectVol_counterexample_three_lower :
    hyperrectVol (lowerSubmarginalBound 3)
      (counterexampleRectLower 3) (counterexampleRectUpper 3) = -(1 / 9 : ℝ) := by
  have heval (v₃ : Fin 3 → unitInterval) :
      lowerSubmarginalBound 3 v₃ = (v₃ 0 : ℝ) * (v₃ 1 : ℝ) * (v₃ 2 : ℝ) -
        min (min (subsetComplementProd v₃ ∅) (subsetComplementProd v₃ {0, 1}))
          (min (subsetComplementProd v₃ {0, 2}) (subsetComplementProd v₃ {1, 2})) := by
    rw [lowerSubmarginalBound_def]
    have hinf :
        (Finset.univ.powerset.filter (fun J : Finset (Fin 3) ↦ Even J.card)).inf'
          ⟨∅, by simp⟩ (subsetComplementProd v₃) =
        min (min (subsetComplementProd v₃ ∅) (subsetComplementProd v₃ {0, 1}))
          (min (subsetComplementProd v₃ {0, 2}) (subsetComplementProd v₃ {1, 2})) :=
      inf_four_finset3 ∅ {0, 1} {0, 2} {1, 2} (by decide) _
    rw [hinf]; simp [MultivariateCopula.indep_apply, Fin.prod_univ_three]
  rw [hyperrectVol_def, sum_univ_finset_fin3]
  simp [heval, subsetComplementProd3_eq, boxVertex_apply, counterexampleRectLower,
    counterexampleRectUpper]
  norm_num

private lemma hyperrectVol_counterexample_three_upper :
    hyperrectVol (upperSubmarginalBound 3)
      (counterexampleRectLower 3) (counterexampleRectUpper 3) = -(1 / 9 : ℝ) := by
  have heval (v₃ : Fin 3 → unitInterval) :
      upperSubmarginalBound 3 v₃ = (v₃ 0 : ℝ) * (v₃ 1 : ℝ) * (v₃ 2 : ℝ) +
        min (min (subsetComplementProd v₃ {0}) (subsetComplementProd v₃ {1}))
          (min (subsetComplementProd v₃ {2}) (subsetComplementProd v₃ {0, 1, 2})) := by
    rw [upperSubmarginalBound_succ_def]
    have hinf :
        (Finset.univ.powerset.filter (fun J : Finset (Fin 3) ↦ Odd J.card)).inf'
          ⟨{(0 : Fin 3)}, by simp⟩ (subsetComplementProd v₃) =
        min (min (subsetComplementProd v₃ {0}) (subsetComplementProd v₃ {1}))
          (min (subsetComplementProd v₃ {2}) (subsetComplementProd v₃ {0, 1, 2})) :=
      inf_four_finset3 {0} {1} {2} {0, 1, 2} (by decide) _
    rw [hinf]; simp [MultivariateCopula.indep_apply, Fin.prod_univ_three]
  rw [hyperrectVol_def, sum_univ_finset_fin3]
  simp [heval, subsetComplementProd3_eq, boxVertex_apply, counterexampleRectLower,
    counterexampleRectUpper]
  norm_num

private lemma hyperrectVol_counterexample_reduce {d : ℕ} (hd : 3 ≤ d)
    (C : (Fin d → unitInterval) → ℝ)
    (hzero : ∀ v : Fin d → unitInterval, (∃ j : Fin d, v j = 0) → C v = 0) :
    hyperrectVol C (counterexampleRectLower d) (counterexampleRectUpper d) =
      ∑ S₀ : Finset (Fin 3), (-1 : ℝ) ^ S₀.card *
        C (boxVertex (counterexampleRectLower d) (counterexampleRectUpper d)
          (S₀.map (Fin.castLEEmb hd))) := by
  let emb : Fin 3 ↪ Fin d := Fin.castLEEmb hd
  let firstThree : Finset (Fin d) := Finset.univ.map emb
  rw [hyperrectVol_def]
  have hsum_sub :
      ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
        C (boxVertex (counterexampleRectLower d) (counterexampleRectUpper d) S) =
      ∑ S ∈ firstThree.powerset, (-1 : ℝ) ^ S.card *
        C (boxVertex (counterexampleRectLower d) (counterexampleRectUpper d) S) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot ↦ ?_).symm
    have hex : ∃ j : Fin d, j ∈ S ∧ 3 ≤ (j : ℕ) := by
      by_contra hall; push Not at hall; apply hSnot; rw [Finset.mem_powerset]
      intro j hjS; exact Finset.mem_map.mpr ⟨⟨j, hall j hjS⟩, Finset.mem_univ _, rfl⟩
    obtain ⟨j, hjS, hj3⟩ := hex
    have hv0 : boxVertex (counterexampleRectLower d) (counterexampleRectUpper d) S j = 0 := by
      have hnot3 : ¬ ((j : ℕ) < 3) := by omega
      simp [boxVertex_apply, counterexampleRectLower, hjS, hnot3]
    rw [hzero _ ⟨j, hv0⟩, mul_zero]
  rw [hsum_sub]
  refine (Finset.sum_nbij (fun S₀ : Finset (Fin 3) ↦ S₀.map emb)
    (fun S₀ _ ↦ Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ S₀)))
    (fun _ _ _ _ hEq ↦ Finset.map_injective emb hEq) ?_ ?_).symm
  · intro S hS
    have hS' := Finset.mem_powerset.mp (Finset.mem_coe.mp hS)
    refine ⟨S.preimage emb emb.injective.injOn, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    ext j; simp only [Finset.mem_map, Finset.mem_preimage, emb]
    refine ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ hi, fun hjS ↦ ?_⟩
    rcases Finset.mem_map.mp (hS' hjS) with ⟨i, _, rfl⟩; exact ⟨i, hjS, rfl⟩
  · intro S₀ _; rw [Finset.card_map]

private lemma boxVertex_counterexample_props {d : ℕ} (hd : 3 ≤ d) (S₀ : Finset (Fin 3)) :
    (∀ j : Fin d, 3 ≤ (j : ℕ) →
      (boxVertex (counterexampleRectLower d) (counterexampleRectUpper d)
        (S₀.map (Fin.castLEEmb hd)) j : ℝ) = 1 / 3) ∧
    (restrictFirstThree hd
      (boxVertex (counterexampleRectLower d) (counterexampleRectUpper d)
        (S₀.map (Fin.castLEEmb hd))) =
      boxVertex (counterexampleRectLower 3) (counterexampleRectUpper 3) S₀) := by
  refine ⟨fun j hj3 ↦ ?_, ?_⟩
  · have hnot3 : ¬ ((j : ℕ) < 3) := by omega
    have hnotmem : j ∉ S₀.map (Fin.castLEEmb hd) := by
      simp only [Finset.mem_map, Fin.castLEEmb_apply, not_exists, not_and]
      rintro i _ rfl; have hi3 : (Fin.castLE hd i : ℕ) < 3 := i.2; omega
    simp [boxVertex_apply, counterexampleRectUpper, hnotmem, hnot3]
  · ext i
    have hi3 : (i : ℕ) < 3 := i.2
    have hmem : Fin.castLE hd i ∈ S₀.map (Fin.castLEEmb hd) ↔ i ∈ S₀ := by
      simp [Fin.castLEEmb_apply]
    by_cases hi : i ∈ S₀
    · have hi' := hmem.mpr hi
      simp [restrictFirstThree, boxVertex_apply, counterexampleRectLower, hi, hi', hi3]
    · have hi' : Fin.castLE hd i ∉ S₀.map (Fin.castLEEmb hd) := fun h ↦ hi (hmem.mp h)
      simp [restrictFirstThree, boxVertex_apply, counterexampleRectUpper, hi, hi', hi3]

private lemma restrictFirstThree_mem_third {d : ℕ} (hd : 3 ≤ d) (S₀ : Finset (Fin 3))
    (i : Fin 3) :
    (restrictFirstThree hd
      (boxVertex (counterexampleRectLower d) (counterexampleRectUpper d)
        (S₀.map (Fin.castLEEmb hd))) i : ℝ) = 1 / 3 ∨
    (restrictFirstThree hd
      (boxVertex (counterexampleRectLower d) (counterexampleRectUpper d)
        (S₀.map (Fin.castLEEmb hd))) i : ℝ) = 2 / 3 := by
  rw [(boxVertex_counterexample_props hd S₀).2]
  by_cases hi : i ∈ S₀ <;>
    simp [boxVertex_apply, counterexampleRectLower, counterexampleRectUpper, hi, i.2]

private lemma hyperrectVol_counterexample_of_tail_scale {d : ℕ} (hd : 3 ≤ d)
    (C : (Fin d → unitInterval) → ℝ) (C₃ : (Fin 3 → unitInterval) → ℝ)
    (hzero : ∀ v : Fin d → unitInterval, (∃ j : Fin d, v j = 0) → C v = 0)
    (hscale : ∀ S₀ : Finset (Fin 3),
      C (boxVertex (counterexampleRectLower d) (counterexampleRectUpper d)
        (S₀.map (Fin.castLEEmb hd))) =
      (1 / 3 : ℝ) ^ (d - 3) * C₃ (restrictFirstThree hd
        (boxVertex (counterexampleRectLower d) (counterexampleRectUpper d)
          (S₀.map (Fin.castLEEmb hd)))))
    (hthree : hyperrectVol C₃ (counterexampleRectLower 3) (counterexampleRectUpper 3) =
      -(1 / 9 : ℝ)) :
    hyperrectVol C (counterexampleRectLower d) (counterexampleRectUpper d) =
      -(1 / (3 : ℝ) ^ (d - 1)) := by
  rw [hyperrectVol_counterexample_reduce hd _ hzero]
  have hsum :
      ∑ S₀ : Finset (Fin 3), (-1 : ℝ) ^ S₀.card *
        C (boxVertex (counterexampleRectLower d) (counterexampleRectUpper d)
          (S₀.map (Fin.castLEEmb hd))) =
      (1 / 3 : ℝ) ^ (d - 3) *
        hyperrectVol C₃ (counterexampleRectLower 3) (counterexampleRectUpper 3) := by
    rw [hyperrectVol_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₀ _ ↦ ?_
    rw [hscale S₀, (boxVertex_counterexample_props hd S₀).2]; ring
  rw [hsum, hthree]
  have hpow : (3 : ℝ) ^ (d - 1) = (3 : ℝ) ^ (d - 3) * (3 : ℝ) ^ 2 := by
    rw [← pow_add, show (d - 3) + 2 = d - 1 by omega]
  rw [hpow, one_div_pow, one_div]; ring

/-- Exact negative hyperrectangle volume $\mu_{S_d}(B) = -3^{-(d-1)}$ on
$B = [1/3, 2/3]^3 \times [0, 1/3]^{d-3}$ for every $d \ge 3$. -/
theorem hyperrectVol_lowerSubmarginalBound_eq {d : ℕ} (hd : 3 ≤ d) :
    hyperrectVol (lowerSubmarginalBound d)
      (counterexampleRectLower d) (counterexampleRectUpper d) = -(1 / (3 : ℝ) ^ (d - 1)) := by
  refine hyperrectVol_counterexample_of_tail_scale hd _ (lowerSubmarginalBound 3)
    (fun _ ⟨j, hj⟩ ↦ lowerSubmarginalBound_eq_zero_of_apply_eq_zero hj) (fun S₀ ↦ ?_)
    hyperrectVol_counterexample_three_lower
  obtain ⟨hv_tail, _⟩ := boxVertex_counterexample_props hd S₀
  have hinf := inf_boolParity_tail_third hd true hv_tail (restrictFirstThree_mem_third hd S₀)
    ⟨∅, by simp [boolParity]⟩ ⟨∅, by simp [boolParity]⟩
  rw [lowerSubmarginalBound_def, lowerSubmarginalBound_def, indep_tail_third hd hv_tail]
  have heq1 : (Finset.univ.powerset.filter (fun J : Finset (Fin d) ↦ Even J.card)) =
      Finset.univ.powerset.filter (fun J : Finset (Fin d) ↦ boolParity true J.card) := rfl
  have heq2 : (Finset.univ.powerset.filter (fun J₀ : Finset (Fin 3) ↦ Even J₀.card)) =
      Finset.univ.powerset.filter (fun J₀ : Finset (Fin 3) ↦ boolParity true J₀.card) := rfl
  simp_rw [heq1, heq2]; rw [hinf]; ring

/-- Exact negative hyperrectangle volume $\mu_{T_d}(B) = -3^{-(d-1)}$ on
$B = [1/3, 2/3]^3 \times [0, 1/3]^{d-3}$ for every $d \ge 3$. -/
theorem hyperrectVol_upperSubmarginalBound_eq {d : ℕ} (hd : 3 ≤ d) :
    hyperrectVol (upperSubmarginalBound d)
      (counterexampleRectLower d) (counterexampleRectUpper d) = -(1 / (3 : ℝ) ^ (d - 1)) := by
  have hzero : ∀ v : Fin d → unitInterval,
      (∃ j : Fin d, v j = 0) → upperSubmarginalBound d v = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    exact fun v ⟨j, hj⟩ ↦ upperSubmarginalBound_eq_zero_of_apply_eq_zero (by omega) hj
  refine hyperrectVol_counterexample_of_tail_scale hd _ (upperSubmarginalBound 3) hzero
    (fun S₀ ↦ ?_) hyperrectVol_counterexample_three_upper
  obtain ⟨hv_tail, _⟩ := boxVertex_counterexample_props hd S₀
  have hinf := inf_boolParity_tail_third hd false hv_tail (restrictFirstThree_mem_third hd S₀)
    ⟨{⟨0, by omega⟩}, by simp [boolParity]⟩ ⟨{(0 : Fin 3)}, by simp [boolParity]⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [upperSubmarginalBound_succ_def, upperSubmarginalBound_succ_def, indep_tail_third hd hv_tail]
  have heq1 : (Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ Odd J.card)) =
      Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ boolParity false J.card) := rfl
  have heq2 : (Finset.univ.powerset.filter (fun J₀ : Finset (Fin 3) ↦ Odd J₀.card)) =
      Finset.univ.powerset.filter (fun J₀ : Finset (Fin 3) ↦ boolParity false J₀.card) := rfl
  simp_rw [heq1, heq2]; rw [hinf]; ring

/-- For every $d \ge 3$, `lowerSubmarginalBound d` is not a multivariate `d`-copula. -/
theorem not_isMultivariateCopula_lowerSubmarginalBound {d : ℕ} (hd : 3 ≤ d) :
    ¬ IsMultivariateCopula d (lowerSubmarginalBound d) := by
  intro hC; rw [isMultivariateCopula_iff] at hC
  have hvol := hC.2.2 (counterexampleRectLower_le_upper d)
  rw [hyperrectVol_lowerSubmarginalBound_eq hd] at hvol
  linarith [show (0 : ℝ) < 1 / (3 : ℝ) ^ (d - 1) by positivity]

/-- For every $d \ge 3$, `upperSubmarginalBound d` is not a multivariate `d`-copula. -/
theorem not_isMultivariateCopula_upperSubmarginalBound {d : ℕ} (hd : 3 ≤ d) :
    ¬ IsMultivariateCopula d (upperSubmarginalBound d) := by
  intro hC; rw [isMultivariateCopula_iff] at hC
  have hvol := hC.2.2 (counterexampleRectLower_le_upper d)
  rw [hyperrectVol_upperSubmarginalBound_eq hd] at hvol
  linarith [show (0 : ℝ) < 1 / (3 : ℝ) ^ (d - 1) by positivity]

/-! ### 2. Exact Supremum Uniform Distance `Δ_{d_∞} = 2^{-d}` and Attainment -/

private lemma card_boolParity_powerset {α : Type*} (b : Bool) (s : Finset α) (hs : s.Nonempty) :
    (s.powerset.filter (fun J ↦ boolParity b J.card)).card = 2 ^ (s.card - 1) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hs
  let P := s.powerset.filter (fun J ↦ boolParity b J.card)
  let Q := s.powerset.filter (fun J ↦ ¬ boolParity b J.card)
  have hbij : P.card = Q.card := by
    refine Finset.card_bij (fun J _ ↦ symmDiff J {x₀}) ?_ ?_ ?_
    · intro J hJ; rcases Finset.mem_filter.mp hJ with ⟨hsub, hp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro i hi; rcases Finset.mem_symmDiff.mp hi with ⟨hiJ, _⟩ | ⟨hi_sing, _⟩
        · exact Finset.mem_powerset.mp hsub hiJ
        · rw [Finset.mem_singleton.mp hi_sing]; exact hx₀
      · exact fun h ↦ ((boolParity_symmDiff_singleton_iff b J x₀).mp h) hp
    · intro J₁ _ J₂ _ hEq; ext i
      have hi := Finset.ext_iff.mp hEq i; simp only [Finset.mem_symmDiff] at hi; tauto
    · intro K hK; rcases Finset.mem_filter.mp hK with ⟨hsub, hnp⟩
      refine ⟨symmDiff K {x₀}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
      · intro i hi; rcases Finset.mem_symmDiff.mp hi with ⟨hiK, _⟩ | ⟨hi_sing, _⟩
        · exact Finset.mem_powerset.mp hsub hiK
        · rw [Finset.mem_singleton.mp hi_sing]; exact hx₀
      · exact (boolParity_symmDiff_singleton_iff b K x₀).mpr hnp
      · ext i; simp only [Finset.mem_symmDiff]; tauto
  have hsum : P.card + Q.card = 2 ^ s.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := s.powerset)
      (p := fun J : Finset α ↦ boolParity b J.card)
    rw [Finset.card_powerset] at hpart; exact hpart
  have hpow : 2 ^ s.card = 2 ^ (s.card - 1) + 2 ^ (s.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x₀, hx₀⟩), pow_succ', two_mul]
  linarith

private lemma card_boolParity_mem_and_notMem {m : ℕ} (hm : 1 ≤ m) (b : Bool)
    (j₀ : Fin (m + 1)) :
    ((Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ boolParity b J.card)).filter
      (fun J ↦ j₀ ∈ J)).card = 2 ^ (m - 1) ∧
    ((Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ boolParity b J.card)).filter
      (fun J ↦ j₀ ∉ J)).card = 2 ^ (m - 1) := by
  let s : Finset (Fin (m + 1)) := Finset.univ.erase j₀
  have hs_card : s.card = m := by simp [s]
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hcard1 := card_boolParity_powerset (!b) s hs_ne
  have hcard2 := card_boolParity_powerset b s hs_ne
  rw [hs_card] at hcard1 hcard2
  have hnot_iff (n : ℕ) : ¬ boolParity b n ↔ boolParity (!b) n := by
    cases b <;> simp [boolParity, Nat.not_even_iff_odd]
  refine ⟨?_, ?_⟩
  · refine (Finset.card_bij (fun J _ ↦ J.erase j₀) ?_ ?_ ?_).trans hcard1
    · intro J hJ; rcases Finset.mem_filter.mp hJ with ⟨hJ1, hj₀⟩
      have hJp : boolParity b J.card := (Finset.mem_filter.mp hJ1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro i hi; simp only [Finset.mem_erase] at hi; simp [s, hi.1]
      · rw [← Finset.card_erase_add_one hj₀, boolParity_add_one] at hJp
        exact (hnot_iff _).mp hJp
    · intro J₁ hJ₁ J₂ hJ₂ hEq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hJ₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hJ₂).2, hEq]
    · intro K hK; rcases Finset.mem_filter.mp hK with ⟨hsub, hp'⟩
      have hj₀K : j₀ ∉ K := fun h ↦ by
        have := Finset.mem_powerset.mp hsub h; simp [s] at this
      refine ⟨insert j₀ K, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_insert_self _ _⟩, Finset.erase_insert hj₀K⟩
      rw [Finset.card_insert_of_notMem hj₀K, boolParity_add_one]; exact (hnot_iff _).mpr hp'
  · refine (Finset.card_bij (fun J _ ↦ J) ?_ ?_ ?_).trans hcard2
    · intro J hJ; rcases Finset.mem_filter.mp hJ with ⟨hJ1, hj₀⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, (Finset.mem_filter.mp hJ1).2⟩
      intro i hi; simp [s, ne_of_mem_of_not_mem hi hj₀]
    · intro _ _ _ _ hEq; exact hEq
    · intro K hK; rcases Finset.mem_filter.mp hK with ⟨hsub, hp⟩
      have hj₀K : j₀ ∉ K := fun h ↦ by
        have := Finset.mem_powerset.mp hsub h; simp [s] at this
      exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, hj₀K⟩, rfl⟩

private lemma prod_subsetComplementProd_family {d : ℕ} (u : Fin d → unitInterval)
    (ℱ : Finset (Finset (Fin d))) :
    (∏ J ∈ ℱ, subsetComplementProd u J) =
      ∏ j : Fin d,
        (1 - (u j : ℝ)) ^ (ℱ.filter (fun J ↦ j ∈ J)).card *
          (u j : ℝ) ^ (ℱ.filter (fun J ↦ j ∉ J)).card := by
  have hsingle (J : Finset (Fin d)) :
      subsetComplementProd u J =
        ∏ j : Fin d, if j ∈ J then 1 - (u j : ℝ) else (u j : ℝ) := by
    rw [subsetComplementProd_def,
      ← Finset.prod_sdiff (s₁ := J) (s₂ := Finset.univ) (Finset.subset_univ J)
        (f := fun j : Fin d ↦ if j ∈ J then 1 - (u j : ℝ) else (u j : ℝ)),
      mul_comm]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun j hj ↦ by
        simp [show j ∉ J from (Finset.mem_sdiff.mp hj).2])
      (Finset.prod_congr rfl fun j hj ↦ by simp [hj])
  simp_rw [hsingle]; rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]

private lemma inf_boolParity_subsetComplementProd_le {m : ℕ} (hm : 1 ≤ m) (b : Bool)
    (u : Fin (m + 1) → unitInterval)
    (hne : (Finset.univ.powerset.filter
      (fun J : Finset (Fin (m + 1)) ↦ boolParity b J.card)).Nonempty) :
    (Finset.univ.powerset.filter
      (fun J : Finset (Fin (m + 1)) ↦ boolParity b J.card)).inf'
      hne (subsetComplementProd u) ≤ 1 / (2 : ℝ) ^ (m + 1) := by
  let ℱ := Finset.univ.powerset.filter (fun J : Finset (Fin (m + 1)) ↦ boolParity b J.card)
  let M : ℝ := ℱ.inf' hne (subsetComplementProd u)
  have hM_nonneg : 0 ≤ M :=
    (Finset.le_inf'_iff _ _).mpr fun J _ ↦ subsetComplementProd_nonneg u J
  have hℱ_card : ℱ.card = 2 ^ m := by
    simpa [ℱ] using
      card_boolParity_powerset b (Finset.univ : Finset (Fin (m + 1))) Finset.univ_nonempty
  have hpow_le : M ^ (2 ^ m) ≤ ∏ J ∈ ℱ, subsetComplementProd u J := by
    have hle : (∏ _ ∈ ℱ, M) ≤ ∏ J ∈ ℱ, subsetComplementProd u J :=
      Finset.prod_le_prod₀ (fun _ _ ↦ hM_nonneg) (fun J hJ ↦ Finset.inf'_le _ hJ)
    simpa [Finset.prod_const, hℱ_card] using hle
  rw [prod_subsetComplementProd_family] at hpow_le
  have hprod_eq :
      (∏ j : Fin (m + 1),
        (1 - (u j : ℝ)) ^ (ℱ.filter (fun J ↦ j ∈ J)).card *
          (u j : ℝ) ^ (ℱ.filter (fun J ↦ j ∉ J)).card) =
      (∏ j : Fin (m + 1), (1 - (u j : ℝ)) * (u j : ℝ)) ^ (2 ^ (m - 1)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    obtain ⟨hc1, hc2⟩ := card_boolParity_mem_and_notMem hm b j
    rw [hc1, hc2, mul_pow]
  have hquad_le :
      (∏ j : Fin (m + 1), (1 - (u j : ℝ)) * (u j : ℝ)) ≤ (1 / 4 : ℝ) ^ (m + 1) := by
    have hle :
        (∏ j : Fin (m + 1), (1 - (u j : ℝ)) * (u j : ℝ)) ≤ ∏ _ : Fin (m + 1), (1 / 4 : ℝ) :=
      Finset.prod_le_prod₀
        (fun j _ ↦ mul_nonneg (unitInterval.one_sub_nonneg (u j)) (unitInterval.nonneg (u j)))
        (fun j _ ↦ by nlinarith [sq_nonneg ((u j : ℝ) - 1 / 2)])
    simpa using hle
  have h2m : 2 ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  have hrhs :
      ((1 / 4 : ℝ) ^ (m + 1)) ^ (2 ^ (m - 1)) = (1 / (2 : ℝ) ^ (m + 1)) ^ (2 ^ m) := by
    have hsq : (1 / 4 : ℝ) ^ (m + 1) = (1 / (2 : ℝ) ^ (m + 1)) ^ 2 := by
      calc (1 / 4 : ℝ) ^ (m + 1) = ((1 / 2 : ℝ) ^ 2) ^ (m + 1) := by norm_num
        _ = ((1 / 2 : ℝ) ^ (m + 1)) ^ 2 := by rw [← pow_mul, mul_comm 2 (m + 1), pow_mul]
        _ = (1 / (2 : ℝ) ^ (m + 1)) ^ 2 := by rw [one_div_pow]
    rw [hsq, ← pow_mul, mul_comm 2 (2 ^ (m - 1)), ← h2m]
  have hfinal : M ^ (2 ^ m) ≤ (1 / (2 : ℝ) ^ (m + 1)) ^ (2 ^ m) := by
    calc M ^ (2 ^ m) ≤ (∏ j : Fin (m + 1), (1 - (u j : ℝ)) * (u j : ℝ)) ^ (2 ^ (m - 1)) :=
          hprod_eq ▸ hpow_le
      _ ≤ ((1 / 4 : ℝ) ^ (m + 1)) ^ (2 ^ (m - 1)) :=
          pow_le_pow_left₀
            (Finset.prod_nonneg fun j _ ↦ mul_nonneg (unitInterval.one_sub_nonneg (u j))
              (unitInterval.nonneg (u j)))
            hquad_le _
      _ = (1 / (2 : ℝ) ^ (m + 1)) ^ (2 ^ m) := hrhs
  exact (pow_le_pow_iff_left₀ hM_nonneg (by positivity) (Nat.ne_of_gt (pow_pos (by decide) m))).mp
    hfinal

private def halfVec (d : ℕ) : Fin d → unitInterval :=
  fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩

private lemma upperSubmarginalBound_halfVec (m : ℕ) :
    upperSubmarginalBound (m + 1) (halfVec (m + 1)) =
      MultivariateCopula.indep (m + 1) (halfVec (m + 1)) + 1 / (2 : ℝ) ^ (m + 1) := by
  rw [upperSubmarginalBound_succ_def]
  congr 1
  have hw (J : Finset (Fin (m + 1))) :
      subsetComplementProd (halfVec (m + 1)) J = 1 / (2 : ℝ) ^ (m + 1) := by
    rw [subsetComplementProd_def]
    have h1 : (∏ _j ∈ J, (1 - (halfVec (m + 1) _j : ℝ))) = (1 / 2 : ℝ) ^ J.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun _ _ ↦ by simp [halfVec]; norm_num
    have h2 :
        (∏ _j ∈ Finset.univ \ J, (halfVec (m + 1) _j : ℝ)) =
          (1 / 2 : ℝ) ^ (Finset.univ \ J).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun _ _ ↦ by simp [halfVec]
    have hcard : J.card + (Finset.univ \ J).card = m + 1 := by
      rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J),
        Finset.card_univ, Fintype.card_fin]
    rw [h1, h2, ← pow_add, hcard, one_div_pow (2 : ℝ) (m + 1)]
  exact le_antisymm
    ((Finset.inf'_le (subsetComplementProd (halfVec (m + 1))) (by simp)).trans_eq (hw {0}))
    ((Finset.le_inf'_iff _ _).mpr fun J _ ↦ (hw J).ge)

/-- Exact formula $\Delta_{d_\infty} = 2^{-d}$ (`d = m + 1 ≥ 2`) for the supremum uniform
distance from $\mathcal{C}_{m+1}^{\Pi_m}$ to `MultivariateCopula.indep (m + 1)`. -/
theorem supUniformDistIndep_eq (m : ℕ) (hm : 1 ≤ m) :
    supUniformDistIndep m = 1 / (2 : ℝ) ^ (m + 1) := by
  have hle : supUniformDistIndep m ≤ 1 / (2 : ℝ) ^ (m + 1) := by
    refine supUniformDistIndep_le fun A hA ↦ uniformDist_le_iff.mpr fun u ↦ ?_
    rw [abs_le]
    have h1 := lowerSubmarginalBound_le_of_hasUniformSubmarginals hA u
    have h2 := le_upperSubmarginalBound_of_hasUniformSubmarginals hA u
    have h3 : MultivariateCopula.indep (m + 1) u - lowerSubmarginalBound (m + 1) u ≤
        1 / (2 : ℝ) ^ (m + 1) := by
      rw [lowerSubmarginalBound_def, sub_sub_cancel]
      exact inf_boolParity_subsetComplementProd_le hm true u ⟨∅, by simp [boolParity]⟩
    have h4 : upperSubmarginalBound (m + 1) u - MultivariateCopula.indep (m + 1) u ≤
        1 / (2 : ℝ) ^ (m + 1) := by
      rw [upperSubmarginalBound_succ_def, add_sub_cancel_left]
      exact inf_boolParity_subsetComplementProd_le hm false u
        ⟨{(0 : Fin (m + 1))}, by simp [boolParity]⟩
    constructor <;> linarith
  obtain ⟨A₀, hA₀, hA₀_val⟩ := exists_copula_eq_upperSubmarginalBound hm (halfVec (m + 1))
  have hge : 1 / (2 : ℝ) ^ (m + 1) ≤ supUniformDistIndep m := by
    have h_abs :
        1 / (2 : ℝ) ^ (m + 1) ≤
          |A₀ (halfVec (m + 1)) - MultivariateCopula.indep (m + 1) (halfVec (m + 1))| := by
      rw [hA₀_val, upperSubmarginalBound_halfVec, add_sub_cancel_left]
      exact le_abs_self _
    exact h_abs.trans
      ((abs_sub_le_uniformDist A₀ (MultivariateCopula.indep (m + 1)) (halfVec (m + 1))).trans
        (uniformDist_indep_le_supUniformDistIndep hA₀))
  exact le_antisymm hle hge

/-- Attainment of the extremal uniform distance $\Delta_{d_\infty} = 2^{-d}$ (`d = m + 1 ≥ 2`):
there exists $A \in \mathcal{C}_{m+1}^{\Pi_m}$ at uniform distance $2^{-(m+1)}$ from
`MultivariateCopula.indep (m + 1)`. -/
theorem exists_uniformDist_indep_eq_supUniformDistIndep (m : ℕ) (hm : 1 ≤ m) :
    ∃ A : MultivariateCopula (m + 1),
      HasUniformSubmarginals A ∧
        uniformDist A (MultivariateCopula.indep (m + 1)) = 1 / (2 : ℝ) ^ (m + 1) := by
  obtain ⟨A₀, hA₀, hA₀_val⟩ := exists_copula_eq_upperSubmarginalBound hm (halfVec (m + 1))
  refine ⟨A₀, hA₀, le_antisymm ?_ ?_⟩
  · rw [← supUniformDistIndep_eq m hm]
    exact uniformDist_indep_le_supUniformDistIndep hA₀
  · have h_abs :
        1 / (2 : ℝ) ^ (m + 1) ≤
          |A₀ (halfVec (m + 1)) - MultivariateCopula.indep (m + 1) (halfVec (m + 1))| := by
      rw [hA₀_val, upperSubmarginalBound_halfVec, add_sub_cancel_left]
      exact le_abs_self _
    exact h_abs.trans
      (abs_sub_le_uniformDist A₀ (MultivariateCopula.indep (m + 1)) (halfVec (m + 1)))

end Papers.arxiv_2608_18286
