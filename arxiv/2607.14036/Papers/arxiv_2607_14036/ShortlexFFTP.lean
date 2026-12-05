module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucía Asencio-Martín and Paloma López-Larios,
"Groups with finitely many shortlex cones", arXiv:2607.14036 (v1),
https://arxiv.org/abs/2607.14036. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Computability.Automata.GeneratingSeries
public import PaperLib.GroupTheory.Growth.Basic
public import Papers.arxiv_2607_14036.WordFellowTravel

/-!
# Shortlex Falsification by Fellow Traveller Property and Rational Growth

This module formalizes the core results of Section 3
(`sec_sl_fftp.tex`, lines 20–251) and Introductory Theorem A
(`sec_intro.tex`, lines 11–13) of Lucía Asencio-Martín and Paloma
López-Larios, *Groups with finitely many shortlex cones* (`arXiv:2607.14036v1`):

- **Shortlex falsification by fellow traveller property (`SL-FFTP`)**: `HasSLFFTPWith`,
  `HasSLFFTP`, and `FFTP ⇒ SL-FFTP` (`hasSLFFTPWith_of_hasFFTPWith`, `hasSLFFTP_of_hasFFTP`).
- **Finitely many shortlex cones and regularity of $\mathrm{SL}_G$**:
  `HasSLFFTP.finite_range_shortlexCone`, `HasSLFFTP.isRegular_shortlexLanguage`, and
  `isRegular_shortlexLanguage_of_hasFFTP`.
- **Rationality of spherical and ball growth series**: equality of the integer generating series of
  `shortlexLanguage (S : Set G)` with `Group.sphericalGrowthSeries S`, and rationality of spherical
  and cumulative ball growth series under regular $\mathrm{SL}_G$ or `HasSLFFTP`.

## Main declarations

- `Papers.arxiv_2607_14036.HasSLFFTPWith`, `Papers.arxiv_2607_14036.HasSLFFTP`,
  `Papers.arxiv_2607_14036.hasSLFFTP_iff_exists_nat`,
  `Papers.arxiv_2607_14036.hasSLFFTPWith_of_hasFFTPWith`,
  `Papers.arxiv_2607_14036.hasSLFFTP_of_hasFFTP`.
- `Papers.arxiv_2607_14036.HasSLFFTP.finite_range_shortlexCone`,
  `Papers.arxiv_2607_14036.HasSLFFTP.isRegular_shortlexLanguage`,
  `Papers.arxiv_2607_14036.isRegular_shortlexLanguage_of_hasFFTP`.
- Inside `Papers.arxiv_2607_14036`:
  `wordCount_shortlexLanguage_eq_sphericalGrowth`,
  `intGeneratingSeries_shortlexLanguage_eq_sphericalGrowthSeries`,
  `isSemiringRational_sphericalGrowthSeries_of_isRegular_shortlexLanguage`,
  `exists_polynomial_mul_sphericalGrowthSeries_of_isRegular_shortlexLanguage`,
  `exists_polynomial_mul_ballGrowthSeries_of_isRegular_shortlexLanguage`,
  `Papers.arxiv_2607_14036.HasSLFFTP.isSemiringRational_sphericalGrowthSeries`,
  `Papers.arxiv_2607_14036.HasSLFFTP.exists_polynomial_mul_sphericalGrowthSeries`,
  `Papers.arxiv_2607_14036.HasSLFFTP.exists_polynomial_mul_ballGrowthSeries`.

## Source correspondence

Corresponds to Section 3 (`sec_sl_fftp.tex`, lines 20–251) and
Introductory Theorem A (`sec_intro.tex`, lines 11–13):
- Definition 3.4 (`sec_sl_fftp.tex:21-23`): `HasSLFFTPWith`, `HasSLFFTP`,
  `hasSLFFTP_iff_exists_nat`.
- Lemma 3.5 (`sec_sl_fftp.tex:30-36`): `hasSLFFTPWith_of_hasFFTPWith`,
  `hasSLFFTP_of_hasFFTP`.
- Proposition 3.6 (`sec_sl_fftp.tex:41-242`):
  `HasSLFFTP.finite_range_shortlexCone`.
- Corollary 3.7 (`sec_sl_fftp.tex:245-247`) and Introductory
  Theorem A (`sec_intro.tex:11-13`): `HasSLFFTP.isRegular_shortlexLanguage`,
  `isRegular_shortlexLanguage_of_hasFFTP`.
- Corollary 3.8 (`sec_sl_fftp.tex:249-251`):
  `wordCount_shortlexLanguage_eq_sphericalGrowth`,
  `intGeneratingSeries_shortlexLanguage_eq_sphericalGrowthSeries`,
  `isSemiringRational_sphericalGrowthSeries_of_isRegular_shortlexLanguage`,
  `exists_polynomial_mul_sphericalGrowthSeries_of_isRegular_shortlexLanguage`,
  `exists_polynomial_mul_ballGrowthSeries_of_isRegular_shortlexLanguage`,
  `HasSLFFTP.isSemiringRational_sphericalGrowthSeries`,
  `HasSLFFTP.exists_polynomial_mul_sphericalGrowthSeries`,
  `HasSLFFTP.exists_polynomial_mul_ballGrowthSeries`.
-/

@[expose] public section

namespace Papers.arxiv_2607_14036

open scoped Computability Pointwise

/-! ### 1. Shortlex Falsification by Fellow Traveller Property (`SL-FFTP`) -/

section SLFFTP
variable {G : Type*} [Group G]

/-- Quantitative shortlex falsification by fellow traveller property (`SL-FFTP`) for `G` with
respect to `S ⊆ G`, a linear order on `↥(S ∪ S⁻¹)`, and constant `K ∈ ℝ`: `0 ≤ K` and every word
`w ∉ shortlexLanguage S` admits a shortlex-smaller word `v` representing the same group element that
asynchronously `K`-fellow travels with `w`. -/
def HasSLFFTPWith (K : ℝ) (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] : Prop :=
  0 ≤ K ∧ ∀ w : List ↥(S ∪ S⁻¹), w ∉ shortlexLanguage S →
    ∃ v : List ↥(S ∪ S⁻¹),
      WordsAsyncFellowTravel K w v ∧ wordEval v = wordEval w ∧ List.Shortlex (· < ·) v w

lemma hasSLFFTPWith_def (K : ℝ) (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] :
    HasSLFFTPWith K S =
      (0 ≤ K ∧ ∀ w : List ↥(S ∪ S⁻¹), w ∉ shortlexLanguage S → ∃ v : List ↥(S ∪ S⁻¹),
        WordsAsyncFellowTravel K w v ∧ wordEval v = wordEval w ∧ List.Shortlex (· < ·) v w) := rfl

@[simp, grind =] lemma hasSLFFTPWith_iff {K : ℝ} {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)] :
    HasSLFFTPWith K S ↔
      0 ≤ K ∧ ∀ w : List ↥(S ∪ S⁻¹), w ∉ shortlexLanguage S → ∃ v : List ↥(S ∪ S⁻¹),
        WordsAsyncFellowTravel K w v ∧ wordEval v = wordEval w ∧ List.Shortlex (· < ·) v w :=
  Iff.rfl

/-- Existential shortlex falsification by fellow traveller property (`SL-FFTP`) for `G` with
respect to `S ⊆ G` and a linear order on `↥(S ∪ S⁻¹)`. -/
def HasSLFFTP (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] : Prop := ∃ K : ℝ, HasSLFFTPWith K S

lemma hasSLFFTP_def (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] :
    HasSLFFTP S = (∃ K : ℝ, HasSLFFTPWith K S) := rfl

@[simp, grind =] lemma hasSLFFTP_iff {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)] :
    HasSLFFTP S ↔ ∃ K : ℝ, HasSLFFTPWith K S := Iff.rfl

/-- Nonnegativity of the `SL-FFTP` constant. -/
lemma HasSLFFTPWith.nonneg {K : ℝ} {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)]
    (h : HasSLFFTPWith K S) : 0 ≤ K := h.1

/-- Any quantitative `HasSLFFTPWith K S` witness yields `HasSLFFTP S`. -/
lemma HasSLFFTPWith.hasSLFFTP {K : ℝ} {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)]
    (h : HasSLFFTPWith K S) : HasSLFFTP S := ⟨K, h⟩

/-- Monotonicity of `HasSLFFTPWith` in the constant `K`. -/
theorem HasSLFFTPWith.mono {K₁ K₂ : ℝ} {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)]
    (h : HasSLFFTPWith K₁ S) (hK : K₁ ≤ K₂) : HasSLFFTPWith K₂ S :=
  ⟨h.1.trans hK, fun w hw ↦ let ⟨v, hft, heval, hlt⟩ := h.2 w hw; ⟨v, hft.mono hK, heval, hlt⟩⟩

/-- `HasSLFFTP S` holds if and only if `HasSLFFTPWith (K : ℝ) S` holds for some natural
number `K ∈ ℕ`. -/
theorem hasSLFFTP_iff_exists_nat {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)] :
    HasSLFFTP S ↔ ∃ K : ℕ, HasSLFFTPWith (K : ℝ) S :=
  ⟨fun ⟨K, hK⟩ ↦ let ⟨N, hKN⟩ := exists_nat_ge K; ⟨N, hK.mono hKN⟩, fun ⟨K, hK⟩ ↦ ⟨K, hK⟩⟩

end SLFFTP

/-! ### 2. FFTP Implies SL-FFTP -/

section FFTPImpliesSLFFTP
variable {G : Type*} [Group G]

/-- Quantitative `FFTP ⇒ SL-FFTP`: if `G` with finite generating set `S` satisfies
`Group.HasFFTPWith K S`, then `G` satisfies `HasSLFFTPWith (2 * K + 1) S` for every linear
order on `↥(S ∪ S⁻¹)`. -/
theorem hasSLFFTPWith_of_hasFFTPWith {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)]
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) {K : ℝ} (hFFTP : Group.HasFFTPWith K S) :
    HasSLFFTPWith (2 * K + 1) S := by
  rw [Group.hasFFTPWith_iff] at hFFTP
  have hK : 0 ≤ K := hFFTP.nonneg
  refine ⟨by linarith, fun w hw_not ↦ ?_⟩
  by_cases htriv : ∃ s ∈ w, (s : G) = 1
  · obtain ⟨s, hs_mem, hs1⟩ := htriv; obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hs_mem
    refine ⟨w₁ ++ w₂, ?_, by simp [hs1], List.Shortlex.of_length_lt (by simp)⟩
    have h0 : WordsAsyncFellowTravel 0 (w₁ ++ s :: w₂) (w₁ ++ w₂) := by
      simpa using wordsAsyncFellowTravel_delete_one w₁ w₂ hs1
    exact h0.mono (by linarith)
  · push Not at htriv
    by_cases hw_geo : IsGeodesicGroupWord S w
    · let u := shortlexRep S (wordEval w)
      have hu_lt : List.Shortlex (· < ·) u w :=
        (shortlex_shortlexRep_le hFin hGen rfl).elim (fun heq ↦ (hw_not heq).elim) id
      have hu_len : u.length = w.length := by rw [length_shortlexRep hFin hGen, hw_geo]
      have hu_lex : List.Lex (· < ·) u w := (List.shortlex_iff_lex hu_len).mp hu_lt
      obtain ⟨w₁, u₂, w₂, x, y, hxy, hu_eq, rfl, hlen₂⟩ :=
        list_exists_eq_append_cons_of_lex_of_length_eq hu_lex hu_len
      have hx_mem : x ∈ u := by rw [hu_eq]; simp
      have hx_ne : (x : G) ≠ 1 := ne_one_of_mem_shortlexRep hFin hGen hx_mem
      let rWord : List ↥(S ∪ S⁻¹) := symmGenInv x :: y :: w₂
      have hr_loop : ∀ s ∈ rWord, (s : G) ≠ 1 := fun s hs ↦
        (List.mem_cons.mp hs).elim (by rintro rfl; simpa using hx_ne)
          (fun hs' ↦ htriv s (List.mem_append_right w₁ hs'))
      have hx_u₂_eq : (x : G) * wordEval u₂ = (y : G) * wordEval w₂ := by
        have heval_uw : wordEval u = wordEval (w₁ ++ y :: w₂) := wordEval_shortlexRep hFin hGen _
        rw [hu_eq, wordEval_append, wordEval_append, wordEval_cons, wordEval_cons] at heval_uw
        exact mul_left_cancel heval_uw
      have hr_eval : wordEval rWord = wordEval u₂ := by
        change wordEval (symmGenInv x :: y :: w₂) = wordEval u₂
        rw [wordEval_cons, wordEval_cons, val_symmGenInv, ← hx_u₂_eq, inv_mul_cancel_left]
      have hu₂_mem : u₂ ∈ shortlexLanguage S := by
        have hu_mem : u ∈ shortlexLanguage S := shortlexRep_mem_shortlexLanguage S _
        rw [hu_eq, show w₁ ++ x :: u₂ = (w₁ ++ [x]) ++ u₂ by simp] at hu_mem
        exact mem_shortlexLanguage_of_append_right hFin hGen hu_mem
      have hu₂_len : u₂.length = Group.wordLength S (wordEval u₂) :=
        length_eq_wordLength_of_mem_shortlexLanguage hFin hGen hu₂_mem
      let pR := toMulCayleyWalk 1 rWord hr_loop
      have hpR_len : pR.length ≤ (SimpleGraph.mulCayley S).dist 1 (1 * wordEval rWord) + 2 := by
        rw [length_toMulCayleyWalk, SimpleGraph.dist_mulCayley_eq_wordLength hGen,
          inv_one, one_mul, one_mul, hr_eval, ← hu₂_len]; simp [rWord, hlen₂]
      obtain ⟨q, _, hq_len, hft_q⟩ :=
        hFFTP.exists_isGeodesic_of_length_le_dist_add_two pR hpR_len
      obtain ⟨v₂, _, hv₂_len, hv₂_eval, hv₂_vert⟩ := exists_word_of_mulCayleyWalk q
      have hv₂_eval' : wordEval v₂ = wordEval u₂ := by
        rw [one_mul, one_mul, hr_eval] at hv₂_eval; exact hv₂_eval.symm
      have hv₂_len' : v₂.length = w₂.length := by
        rw [hv₂_len, hq_len, SimpleGraph.dist_mulCayley_eq_wordLength hGen, inv_one, one_mul,
          one_mul, hr_eval, ← hu₂_len, hlen₂]
      have hft_rv : WordsAsyncFellowTravel (2 * K) rWord v₂ :=
        wordsAsyncFellowTravel_of_walk (length_toMulCayleyWalk 1 rWord hr_loop).symm
          hv₂_len (getVert_toMulCayleyWalk 1 rWord hr_loop) hv₂_vert hft_q
      have hft_cancel : WordsAsyncFellowTravel 1 (y :: w₂) (x :: rWord) := by
        have hc := wordsAsyncFellowTravel_cancel_pair ([] : List ↥(S ∪ S⁻¹)) (y :: w₂)
          (s := x) (t := symmGenInv x) (by simp)
        simpa [rWord] using hc.symm
      have hft_comb : WordsAsyncFellowTravel (2 * K + 1) (w₁ ++ y :: w₂) (w₁ ++ x :: v₂) := by
        simpa [add_comm] using (hft_cancel.trans (hft_rv.append_left [x])).append_left w₁
      refine ⟨w₁ ++ x :: v₂, hft_comb, ?_, ?_⟩
      · rw [wordEval_append, wordEval_cons, hv₂_eval', hx_u₂_eq, ← wordEval_cons, ← wordEval_append]
      · exact List.Shortlex.of_lex (by simp [hv₂_len'])
          ((list_lex_append_left_iff w₁ (x :: v₂) (y :: w₂)).mpr (List.Lex.rel hxy))
    · let p := toMulCayleyWalk 1 w htriv
      have hp_not_geo : ¬ p.IsGeodesic := by rwa [isGeodesic_toMulCayleyWalk_iff hGen]
      obtain ⟨q, hq_lt, hft_q⟩ := hFFTP.2 p hp_not_geo
      obtain ⟨v, _, hv_len, hv_eval, hv_vert⟩ := exists_word_of_mulCayleyWalk q
      have hft_wv : WordsAsyncFellowTravel K w v :=
        wordsAsyncFellowTravel_of_walk (length_toMulCayleyWalk 1 w htriv).symm
          hv_len (getVert_toMulCayleyWalk 1 w htriv) hv_vert hft_q
      refine ⟨v, hft_wv.mono (by linarith), by simpa using hv_eval.symm, ?_⟩
      exact List.Shortlex.of_length_lt (hv_len ▸ hq_lt.trans_eq (length_toMulCayleyWalk 1 w htriv))

/-- If a group `G` with finite generating set `S` satisfies `Group.HasFFTP S`, then `G` satisfies
`HasSLFFTP S` with respect to every linear order on `↥(S ∪ S⁻¹)`. -/
theorem hasSLFFTP_of_hasFFTP {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)]
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) (hFFTP : Group.HasFFTP S) : HasSLFFTP S := by
  obtain ⟨K, hK⟩ := Group.hasFFTP_iff_exists.mp hFFTP
  exact (hasSLFFTPWith_of_hasFFTPWith hFin hGen hK).hasSLFFTP

end FFTPImpliesSLFFTP

/-! ### 3. SL-FFTP Implies Finitely Many Shortlex Cones and Regularity of $\mathrm{SL}_G$ -/

section FiniteShortlexCones
variable {G : Type*} [Group G]

private lemma lex_trans_lt {α : Type*} [LinearOrder α] :
    ∀ {u v w : List α}, List.Lex (· < ·) u v → List.Lex (· < ·) v w → List.Lex (· < ·) u w
  | _, _, _, .nil, .cons _ | _, _, _, .nil, .rel _ => .nil
  | _, _, _, .rel h₁, .rel h₂ => .rel (h₁.trans h₂)
  | _, _, _, .rel h₁, .cons _ => .rel h₁
  | _, _, _, .cons _, .rel h₂ => .rel h₂
  | _, _, _, .cons h₁, .cons h₂ => .cons (lex_trans_lt h₁ h₂)

private lemma lex_of_lex_append_of_not_prefix {α : Type*} [LT α] :
    ∀ {a c : List α} {b d : List α},
      List.Lex (· < ·) (a ++ b) (c ++ d) → ¬ c <+: a → List.Lex (· < ·) a c
  | [], [], _, _, _, hnp => (hnp List.nil_prefix).elim
  | [], _ :: _, _, _, _, _ => .nil
  | _ :: _, [], _, _, _, hnp => (hnp List.nil_prefix).elim
  | _ :: a, _ :: c, b, d, h, hnp => by
    rw [List.cons_append, List.cons_append] at h
    cases h with
    | rel hlt => exact .rel hlt
    | cons hlex =>
      exact .cons (lex_of_lex_append_of_not_prefix hlex
        (fun hp ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)))

private lemma wordLength_mul_sub_mem_Icc {S : Set G} (hGen : Subgroup.closure S = ⊤)
    {K : ℕ} (g : G) {h : G} (hh : Group.wordLength S h ≤ K) :
    ((Group.wordLength S (g * h) : ℤ) - (Group.wordLength S g : ℤ)) ∈
      Set.Icc (-(K : ℤ)) (K : ℤ) := by
  have h1 := Group.wordLength_mul_le hGen g h
  have h2 : Group.wordLength S g ≤ Group.wordLength S (g * h) + Group.wordLength S h := by
    simpa [mul_assoc] using Group.wordLength_mul_le hGen (g * h) h⁻¹
  exact ⟨by omega, by omega⟩

private noncomputable def shortlexBallSignature {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)]
    (hGen : Subgroup.closure S = ⊤) (K : ℕ) (g : G)
    (h : ↥{x : G | Group.wordLength S x ≤ K}) :
    ↥(Set.Icc (-(K : ℤ)) (K : ℤ)) × Bool × Bool := by
  classical
  exact (⟨(Group.wordLength S (g * h.1) : ℤ) - (Group.wordLength S g : ℤ),
      wordLength_mul_sub_mem_Icc hGen g h.2⟩,
    decide (List.Lex (· < ·) (shortlexRep S (g * h.1)) (shortlexRep S g)),
    decide (shortlexRep S (g * h.1) <+: shortlexRep S g))

private lemma mem_shortlexCone_of_signature_eq {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)]
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) {K : ℕ}
    (hSL : HasSLFFTPWith (K : ℝ) S) {g g' : G}
    (hSig : shortlexBallSignature hGen K g = shortlexBallSignature hGen K g')
    {w : List ↥(S ∪ S⁻¹)} (hwg : w ∈ shortlexCone S g) : w ∈ shortlexCone S g' := by
  by_contra hwg'
  rw [mem_shortlexCone_iff] at hwg hwg'
  have hmin_g := (mem_shortlexLanguage_iff_isShortlexMinRep hFin hGen).mp hwg
  obtain ⟨v, hft, hv_eval, hv_lt⟩ := hSL.2 (shortlexRep S g' ++ w) hwg'
  obtain ⟨f, _, _, _, hf_dist, _⟩ := hft
  let i₀ : Fin ((shortlexRep S g' ++ w).length + 1) := ⟨(shortlexRep S g').length, by simp⟩
  have hvert_i₀ : wordVert 1 (shortlexRep S g' ++ w) i₀.1 = g' := by
    rw [wordVert_append_of_le 1 w (le_rfl : i₀.1 ≤ _),
      show i₀.1 = (shortlexRep S g').length from rfl, wordVert_length, one_mul,
      wordEval_shortlexRep hFin hGen]
  let j₀ : ℕ := (f i₀).1; let vPref := v.take j₀; let u := v.drop j₀
  have hv_split : v = vPref ++ u := (List.take_append_drop j₀ v).symm
  let h : G := g'⁻¹ * wordEval vPref
  have hg'h : g' * h = wordEval vPref := mul_inv_cancel_left g' (wordEval vPref)
  have hh_le : Group.wordLength S h ≤ K := by
    have hd := (SimpleGraph.walkDistLe_mulCayley_iff_wordLength_le hGen).mp (hf_dist i₀)
    rw [hvert_i₀, wordVert_one] at hd; exact_mod_cast hd
  have hSig_h := congrFun hSig ⟨h, hh_le⟩
  have hΔ : (Group.wordLength S (g * h) : ℤ) - (Group.wordLength S g : ℤ) =
      (Group.wordLength S (g' * h) : ℤ) - (Group.wordLength S g' : ℤ) :=
    congrArg Subtype.val (congrArg Prod.fst hSig_h)
  have hL : List.Lex (· < ·) (shortlexRep S (g * h)) (shortlexRep S g) ↔
      List.Lex (· < ·) (shortlexRep S (g' * h)) (shortlexRep S g') := by
    classical exact decide_eq_decide.mp (congrArg (Prod.fst ∘ Prod.snd) hSig_h)
  have hP : shortlexRep S (g * h) <+: shortlexRep S g ↔
      shortlexRep S (g' * h) <+: shortlexRep S g' := by
    classical exact decide_eq_decide.mp (congrArg (Prod.snd ∘ Prod.snd) hSig_h)
  have hhu_eval : h * wordEval u = wordEval w := by
    refine mul_left_cancel (a := g') ?_
    calc
      g' * (h * wordEval u) = (g' * h) * wordEval u := (mul_assoc g' h _).symm
      _ = wordEval v := by rw [hg'h, hv_split, wordEval_append]
      _ = g' * wordEval w := by rw [hv_eval, wordEval_append, wordEval_shortlexRep hFin hGen]
  have hcand_eval : wordEval (shortlexRep S (g * h) ++ u) = wordEval (shortlexRep S g ++ w) := by
    rw [wordEval_append, wordEval_append, wordEval_shortlexRep hFin hGen,
      wordEval_shortlexRep hFin hGen, mul_assoc, hhu_eval]
  have hlen_gh := length_shortlexRep hFin hGen (g * h)
  have hlen_g := length_shortlexRep hFin hGen g
  have hlen_g'h := length_shortlexRep hFin hGen (g' * h)
  have hlen_g' := length_shortlexRep hFin hGen g'
  have hlen_pref_ge : (shortlexRep S (g' * h)).length ≤ vPref.length := by
    rw [hlen_g'h, hg'h]; exact wordLength_le_length_wordEval vPref
  have hv_len_sum : v.length = vPref.length + u.length := by
    conv_lhs => rw [hv_split]
    exact List.length_append
  rcases List.shortlex_def.mp hv_lt with hv_len_lt | ⟨hv_len_eq, hv_lex⟩
  · rw [List.length_append] at hv_len_lt
    refine hmin_g.2 (shortlexRep S (g * h) ++ u) hcand_eval (List.Shortlex.of_length_lt ?_)
    rw [List.length_append, List.length_append]; omega
  · by_cases hpref_g' : shortlexRep S g' <+: v
    · obtain ⟨u₀, rfl⟩ := hpref_g'
      have hu₀_len : u₀.length = w.length := by simp only [List.length_append] at hv_len_eq; omega
      have hu₀_eval : wordEval u₀ = wordEval w := by
        rw [wordEval_append, wordEval_append, wordEval_shortlexRep hFin hGen] at hv_eval
        exact mul_left_cancel hv_eval
      have hu₀_lex : List.Lex (· < ·) u₀ w :=
        (list_lex_append_left_iff (shortlexRep S g') u₀ w).mp hv_lex
      exact hmin_g.2 (shortlexRep S g ++ u₀)
        (by rw [wordEval_append, wordEval_append, hu₀_eval])
        (List.Shortlex.of_lex (by simp [hu₀_len])
          ((list_lex_append_left_iff (shortlexRep S g) u₀ w).mpr hu₀_lex))
    · by_cases hlen_pref_gt : (shortlexRep S (g' * h)).length < vPref.length
      · rw [List.length_append] at hv_len_eq
        refine hmin_g.2 (shortlexRep S (g * h) ++ u) hcand_eval (List.Shortlex.of_length_lt ?_)
        rw [List.length_append, List.length_append]; omega
      · have hlen_pref_eq : (shortlexRep S (g' * h)).length = vPref.length := by omega
        have hcand_len :
            (shortlexRep S (g * h) ++ u).length = (shortlexRep S g ++ w).length := by
          rw [List.length_append, List.length_append]; rw [List.length_append] at hv_len_eq; omega
        have hrep_le_pref : shortlexRep S (g' * h) = vPref ∨
            List.Lex (· < ·) (shortlexRep S (g' * h)) vPref :=
          (shortlex_shortlexRep_le hFin hGen hg'h.symm).imp_right
            (List.shortlex_iff_lex hlen_pref_eq).mp
        by_cases hP_g' : shortlexRep S (g' * h) <+: shortlexRep S g'
        · obtain ⟨w₁, hw₁_eq⟩ := hP_g'; obtain ⟨w₁', hw₁'_eq⟩ := hP.mpr ⟨w₁, hw₁_eq⟩
          have hw₁_mem : w₁ ∈ shortlexLanguage S := by
            have hm := shortlexRep_mem_shortlexLanguage S g'; rw [← hw₁_eq] at hm
            exact mem_shortlexLanguage_of_append_right hFin hGen hm
          have hw₁'_mem : w₁' ∈ shortlexLanguage S := by
            have hm := shortlexRep_mem_shortlexLanguage S g; rw [← hw₁'_eq] at hm
            exact mem_shortlexLanguage_of_append_right hFin hGen hm
          have hw₁_eq_w₁' : w₁ = w₁' := by
            have he₁ : g' * (h * wordEval w₁) = g' * 1 := by
              rw [← mul_assoc, ← wordEval_shortlexRep hFin hGen (g' * h), ← wordEval_append,
                hw₁_eq, wordEval_shortlexRep hFin hGen, mul_one]
            have he₂ : g * (h * wordEval w₁') = g * 1 := by
              rw [← mul_assoc, ← wordEval_shortlexRep hFin hGen (g * h), ← wordEval_append,
                hw₁'_eq, wordEval_shortlexRep hFin hGen, mul_one]
            have hh1 : h * wordEval w₁ = 1 := mul_left_cancel he₁
            have hh2 : h * wordEval w₁' = 1 := mul_left_cancel he₂
            rw [← mem_shortlexLanguage_iff.mp hw₁_mem, mul_left_cancel (hh1.trans hh2.symm),
              mem_shortlexLanguage_iff.mp hw₁'_mem]
          have hlex_rep_u :
              List.Lex (· < ·) (shortlexRep S (g' * h) ++ u) (shortlexRep S g' ++ w) :=
            hrep_le_pref.elim (fun heq ↦ by rwa [heq, ← hv_split]) fun hlex_pref ↦
              lex_trans_lt (hv_split ▸ (list_lex_append_right_of_length_eq hlen_pref_eq).mpr
                hlex_pref) hv_lex
          rw [← hw₁_eq, List.append_assoc] at hlex_rep_u
          have hlex_u_w₁w :=
            (list_lex_append_left_iff (shortlexRep S (g' * h)) u (w₁ ++ w)).mp hlex_rep_u
          have hlex_cand :
              List.Lex (· < ·) (shortlexRep S (g * h) ++ u) (shortlexRep S g ++ w) := by
            rw [← hw₁'_eq, ← hw₁_eq_w₁', List.append_assoc]
            exact (list_lex_append_left_iff (shortlexRep S (g * h)) u (w₁ ++ w)).mpr hlex_u_w₁w
          exact hmin_g.2 (shortlexRep S (g * h) ++ u) hcand_eval
            (List.Shortlex.of_lex hcand_len hlex_cand)
        · have hnot_pref_vPref : ¬ shortlexRep S g' <+: vPref := fun hp ↦
            hpref_g' (hv_split ▸ hp.trans (List.prefix_append vPref u))
          have hlex_vPref : List.Lex (· < ·) vPref (shortlexRep S g') :=
            lex_of_lex_append_of_not_prefix (hv_split ▸ hv_lex) hnot_pref_vPref
          have hlex_g' : List.Lex (· < ·) (shortlexRep S (g' * h)) (shortlexRep S g') :=
            hrep_le_pref.elim (fun heq ↦ heq ▸ hlex_vPref) (fun hl ↦ lex_trans_lt hl hlex_vPref)
          exact hmin_g.2 (shortlexRep S (g * h) ++ u) hcand_eval
            (List.Shortlex.of_lex hcand_len
              (list_lex_append_of_not_prefix (hL.mpr hlex_g') (mt hP.mp hP_g') u w))

/-- If a group `G` with finite generating set `S` satisfies `HasSLFFTP S` with respect to a
linear order on `↥(S ∪ S⁻¹)`, then `G` has only finitely many shortlex cones
`Set.range (shortlexCone S)`. -/
theorem HasSLFFTP.finite_range_shortlexCone {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)]
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) (hSL : HasSLFFTP S) :
    (Set.range (shortlexCone S)).Finite := by
  obtain ⟨K, hK⟩ := hasSLFFTP_iff_exists_nat.mp hSL
  have : Finite ↥{x : G | Group.wordLength S x ≤ K} :=
    (Group.finite_setOf_wordLength_le hGen hFin K).to_subtype
  have : Finite ↥(Set.Icc (-(K : ℤ)) (K : ℤ)) := (Set.finite_Icc _ _).to_subtype
  let fSig := shortlexBallSignature (S := S) hGen K
  have hcone_eq : ∀ {g g' : G}, fSig g = fSig g' → shortlexCone S g = shortlexCone S g' :=
    fun hEq ↦ Set.ext fun _ ↦ ⟨mem_shortlexCone_of_signature_eq hFin hGen hK hEq,
      mem_shortlexCone_of_signature_eq hFin hGen hK hEq.symm⟩
  refine (Set.finite_range
      (fun σ : ↥(Set.range fSig) ↦ shortlexCone S σ.2.choose)).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨fSig g, g, rfl⟩, hcone_eq (⟨fSig g, g, rfl⟩ : ↥(Set.range fSig)).2.choose_spec⟩

/-- If a group `G` with finite generating set `S` satisfies `HasSLFFTP S` with respect to a
linear order on `↥(S ∪ S⁻¹)`, then `shortlexLanguage S` is regular (Theorem A). -/
theorem HasSLFFTP.isRegular_shortlexLanguage {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)]
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) (hSL : HasSLFFTP S) :
    (shortlexLanguage S).IsRegular :=
  (finite_range_shortlexCone_iff_isRegular hFin hGen).mp (hSL.finite_range_shortlexCone hFin hGen)

/-- If a group `G` with finite generating set `S` satisfies `Group.HasFFTP S`, then
`shortlexLanguage S` is regular for every linear order on `↥(S ∪ S⁻¹)`. -/
theorem isRegular_shortlexLanguage_of_hasFFTP {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)]
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) (hFFTP : Group.HasFFTP S) :
    (shortlexLanguage S).IsRegular :=
  (hasSLFFTP_of_hasFFTP hFin hGen hFFTP).isRegular_shortlexLanguage hFin hGen

end FiniteShortlexCones

/-! ### 4. Regularity of $\mathrm{SL}_G$ Implies Rational Growth -/

section RationalGrowth
variable {G : Type*} [Group G]

/-- For a finite generating set `S : Finset G` (`⟨S⟩ = G`) and any linear order on
`↥((S : Set G) ∪ (S : Set G)⁻¹)`, the number of length-`n` words in
`shortlexLanguage (S : Set G)` equals `Group.sphericalGrowth S n`. -/
theorem wordCount_shortlexLanguage_eq_sphericalGrowth (S : Finset G)
    [LinearOrder ↥((S : Set G) ∪ (S : Set G)⁻¹)]
    (hGen : Subgroup.closure (S : Set G) = ⊤) (n : ℕ) :
    (shortlexLanguage (S : Set G)).wordCount n = Group.sphericalGrowth S n := by
  rw [Language.wordCount_def, Group.sphericalGrowth_def]
  let e₀ := shortlexLanguageEquiv S.finite_toSet hGen
  let e : ↥{w : List ↥((S : Set G) ∪ (S : Set G)⁻¹) |
      w ∈ shortlexLanguage (S : Set G) ∧ w.length = n} ≃
      ↥{g : G | g ∈ Subgroup.closure (S : Set G) ∧ Group.wordLength (S : Set G) g = n} :=
    { toFun := fun x ↦ ⟨e₀.symm ⟨x.1, x.2.1⟩, hGen ▸ Subgroup.mem_top _, by
        have hlen := length_shortlexLanguageEquiv S.finite_toSet hGen (e₀.symm ⟨x.1, x.2.1⟩)
        rw [e₀.apply_symm_apply] at hlen; exact hlen.symm.trans x.2.2⟩
      invFun := fun y ↦ ⟨(e₀ y.1).1, (e₀ y.1).2,
        (length_shortlexLanguageEquiv S.finite_toSet hGen y.1).trans y.2.2⟩
      left_inv := fun x ↦ Subtype.ext (by
        change (e₀ (e₀.symm ⟨x.1, x.2.1⟩)).1 = x.1; rw [e₀.apply_symm_apply])
      right_inv := fun y ↦ Subtype.ext (e₀.symm_apply_apply y.1) }
  exact Nat.card_congr e

/-- For a finite generating set `S : Finset G` (`⟨S⟩ = G`), the integer length generating series of
`shortlexLanguage (S : Set G)` coincides with `Group.sphericalGrowthSeries S`. -/
theorem intGeneratingSeries_shortlexLanguage_eq_sphericalGrowthSeries (S : Finset G)
    [LinearOrder ↥((S : Set G) ∪ (S : Set G)⁻¹)] (hGen : Subgroup.closure (S : Set G) = ⊤) :
    (shortlexLanguage (S : Set G)).intGeneratingSeries = Group.sphericalGrowthSeries S := by
  ext n; simp [wordCount_shortlexLanguage_eq_sphericalGrowth S hGen n]

/-- If `G` is generated by `S : Finset G` and `shortlexLanguage (S : Set G)` is regular, then
`Group.sphericalGrowthSeries S` is `ℤ`-semiring-rational. -/
theorem isSemiringRational_sphericalGrowthSeries_of_isRegular_shortlexLanguage {S : Finset G}
    [LinearOrder ↥((S : Set G) ∪ (S : Set G)⁻¹)] (hGen : Subgroup.closure (S : Set G) = ⊤)
    (hReg : (shortlexLanguage (S : Set G)).IsRegular) :
    (Group.sphericalGrowthSeries S).IsSemiringRational := by
  have := finite_subtype_union_inv S.finite_toSet
  rw [← intGeneratingSeries_shortlexLanguage_eq_sphericalGrowthSeries S hGen]
  exact hReg.isSemiringRational_intGeneratingSeries

/-- If `G` is generated by `S : Finset G` and `shortlexLanguage (S : Set G)` is regular, then
there exist `P, Q : Polynomial ℤ` with `Q.coeff 0 = 1` and
`Q * Group.sphericalGrowthSeries S = P`. -/
theorem exists_polynomial_mul_sphericalGrowthSeries_of_isRegular_shortlexLanguage {S : Finset G}
    [LinearOrder ↥((S : Set G) ∪ (S : Set G)⁻¹)] (hGen : Subgroup.closure (S : Set G) = ⊤)
    (hReg : (shortlexLanguage (S : Set G)).IsRegular) :
    ∃ P Q : Polynomial ℤ,
      Q.coeff 0 = 1 ∧
        (Q : PowerSeries ℤ) * Group.sphericalGrowthSeries S = (P : PowerSeries ℤ) := by
  have := finite_subtype_union_inv S.finite_toSet
  rw [← intGeneratingSeries_shortlexLanguage_eq_sphericalGrowthSeries S hGen]
  exact hReg.exists_polynomial_mul_intGeneratingSeries_eq

/-- If `G` is generated by `S : Finset G` and `shortlexLanguage (S : Set G)` is regular, then
there exist `P, Q : Polynomial ℤ` with `Q.coeff 0 = 1` and `Q * Group.ballGrowthSeries S = P`. -/
theorem exists_polynomial_mul_ballGrowthSeries_of_isRegular_shortlexLanguage {S : Finset G}
    [LinearOrder ↥((S : Set G) ∪ (S : Set G)⁻¹)] (hGen : Subgroup.closure (S : Set G) = ⊤)
    (hReg : (shortlexLanguage (S : Set G)).IsRegular) :
    ∃ P Q : Polynomial ℤ,
      Q.coeff 0 = 1 ∧ (Q : PowerSeries ℤ) * Group.ballGrowthSeries S = (P : PowerSeries ℤ) := by
  obtain ⟨P, Q, hQ0, hQP⟩ :=
    exists_polynomial_mul_sphericalGrowthSeries_of_isRegular_shortlexLanguage hGen hReg
  refine ⟨P, Q * (1 - Polynomial.X), by simp [hQ0], ?_⟩
  rw [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, mul_assoc,
    Group.one_sub_X_mul_ballGrowthSeries, hQP]

/-- Under `HasSLFFTP (S : Set G)`, `Group.sphericalGrowthSeries S` is `ℤ`-semiring-rational. -/
theorem HasSLFFTP.isSemiringRational_sphericalGrowthSeries {S : Finset G}
    [LinearOrder ↥((S : Set G) ∪ (S : Set G)⁻¹)]
    (hGen : Subgroup.closure (S : Set G) = ⊤) (hSL : HasSLFFTP (S : Set G)) :
    (Group.sphericalGrowthSeries S).IsSemiringRational :=
  isSemiringRational_sphericalGrowthSeries_of_isRegular_shortlexLanguage hGen
    (hSL.isRegular_shortlexLanguage S.finite_toSet hGen)

/-- Under `HasSLFFTP (S : Set G)`, `Group.sphericalGrowthSeries S` is rational over `ℤ[X]`. -/
theorem HasSLFFTP.exists_polynomial_mul_sphericalGrowthSeries {S : Finset G}
    [LinearOrder ↥((S : Set G) ∪ (S : Set G)⁻¹)]
    (hGen : Subgroup.closure (S : Set G) = ⊤) (hSL : HasSLFFTP (S : Set G)) :
    ∃ P Q : Polynomial ℤ,
      Q.coeff 0 = 1 ∧ (Q : PowerSeries ℤ) * Group.sphericalGrowthSeries S = (P : PowerSeries ℤ) :=
  exists_polynomial_mul_sphericalGrowthSeries_of_isRegular_shortlexLanguage hGen
    (hSL.isRegular_shortlexLanguage S.finite_toSet hGen)

/-- Under `HasSLFFTP (S : Set G)`, `Group.ballGrowthSeries S` is rational over `ℤ[X]`. -/
theorem HasSLFFTP.exists_polynomial_mul_ballGrowthSeries {S : Finset G}
    [LinearOrder ↥((S : Set G) ∪ (S : Set G)⁻¹)]
    (hGen : Subgroup.closure (S : Set G) = ⊤) (hSL : HasSLFFTP (S : Set G)) :
    ∃ P Q : Polynomial ℤ,
      Q.coeff 0 = 1 ∧ (Q : PowerSeries ℤ) * Group.ballGrowthSeries S = (P : PowerSeries ℤ) :=
  exists_polynomial_mul_ballGrowthSeries_of_isRegular_shortlexLanguage hGen
    (hSL.isRegular_shortlexLanguage S.finite_toSet hGen)

end RationalGrowth

end Papers.arxiv_2607_14036

end
