module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "The derived set of multiple
   star polylogarithms", arXiv:2609.03653, https://arxiv.org/abs/2609.03653. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03653.BinaryCoords
public import Papers.arxiv_2609_03653.Limits

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuity in the Symbolic Binary Coordinate and Boundary Extension

Formalizes Proposition `indexcontinuity` in Section 5 of Jiangtao
Li's paper *The derived set of multiple star polylogarithms* (`arXiv:2609.03653`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Dyadic upper-side estimate (`\eqref{dyadicuniform}`), lower-side identification via Proposition
  `speciallimits` `(ii)`, and continuity of `b ↦ infCoeffA (invBinaryCoord b) n` on `(0, 1]`.
* Locally uniform convergence `tendstoLocallyUniformlyOn_infH_invBinaryCoord` on `halfPlaneD` and
  joint continuity `continuousOn_infH_binary_halfPlaneD` on `(0, 1] × \mathcal{D}`.
* Closed-disc series representation of `infH k` on `admInfSet`, common summable majorants near
  `b₀ ∈ (0, 1/2)`, and joint continuity `continuousOn_infH_binary_omegaParamSet` on `omegaParamSet`.

## Source correspondence

Corresponds to Proposition `indexcontinuity` and `\eqref{dyadicuniform}` in Section 5 of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2609_03653

/-! ### Quantitative Dyadic Estimates and Coefficient Continuity on `(0, 1]` -/

section CoefficientContinuity

/-- Upper bound `coeffA (a :: ks) n ≤ 1 / (n + 1) ^ (a - 1)`. -/
theorem coeffA_le_inv_pow_sub_one (a : ℕ+) (ks : List ℕ+) (n : ℕ) :
    coeffA (a :: ks) n ≤ 1 / (n + 1 : ℝ) ^ ((a : ℕ) - 1) := by
  rw [coeffA_cons]
  have hsum : (∑ m : MultipleZeta.BoundedAntitone ks.length n,
      ∏ i : Fin ks.length, 1 / (((m.1 i : ℕ) + 1 : ℝ) ^ (ks[i] : ℕ))) ≤ (n + 1 : ℝ) :=
    (sum_boundedAntitone_le_nestedHarmonicS (fun i ↦ ks[i]) n).trans
      (by exact_mod_cast nestedHarmonicS_le_self ks.length (n + 1))
  calc (1 / ((n + 1 : ℝ) ^ (a : ℕ))) * _
      ≤ (1 / ((n + 1 : ℝ) ^ (a : ℕ))) * (n + 1 : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 / ((n + 1 : ℝ) ^ ((a : ℕ) - 1)) := by
        have ha : 1 ≤ (a : ℕ) := a.2
        conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
        field_simp

/-- Upper bound `infCoeffA k n ≤ 1 / (n + 1) ^ (k 0 - 1)` for every infinite index `k`. -/
theorem infCoeffA_le_inv_pow_sub_one (k : ℕ → ℕ+) (n : ℕ) :
    infCoeffA k n ≤ 1 / (n + 1 : ℝ) ^ ((k 0 : ℕ) - 1) := by
  refine le_of_tendsto (tendsto_coeffA_infPrefix k n) (Eventually.of_forall fun r ↦ ?_)
  have hpre : infPrefix k (r + 1) = k 0 :: List.ofFn (fun i : Fin r ↦ k (i + 1)) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by cases i <;> simp
  rw [hpre]; exact coeffA_le_inv_pow_sub_one (k 0) _ n

/-- Appending `(q + 1) :: tail` to `p` gives a coefficient at most that of `p ++ [q]`. -/
theorem coeffA_append_cons_succ_le (p : List ℕ+) (q : ℕ+) (tail : List ℕ+) (n : ℕ) :
    coeffA (p ++ (q + 1) :: tail) n ≤ coeffA (p ++ [q]) n := by
  induction p generalizing n with
  | nil =>
    rw [List.nil_append, List.nil_append, coeffA_singleton]
    exact coeffA_le_inv_pow_sub_one (q + 1) tail n
  | cons a ps ih =>
    induction a using pnat_induction with
    | h1 =>
      simp only [List.cons_append]
      rw [coeffA_one_cons (by simp), coeffA_one_cons (by simp)]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ by simpa only [List.cons_append] using ih j)
        (by positivity)
    | hsucc _ ihb =>
      simp only [List.cons_append]
      rw [coeffA_cons_add_one, coeffA_cons_add_one]
      exact mul_le_mul_of_nonneg_left ihb (by positivity)

/-- At fixed prefix `p` and degree `n`, `q ↦ coeffA (p ++ [q]) n` is antitone on `ℕ+`. -/
theorem coeffA_append_singleton_antitone (p : List ℕ+) (n : ℕ) :
    Antitone (fun q : ℕ+ ↦ coeffA (p ++ [q]) n) := by
  intro q₁ q₂ hq
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hq : (q₁ : ℕ) ≤ q₂); clear hq
  induction d generalizing q₂ with
  | zero => exact (Subtype.ext (hd.trans (add_zero _)).symm) ▸ le_rfl
  | succ d ih =>
    let q' : ℕ+ := ⟨(q₁ : ℕ) + d, Nat.add_pos_left q₁.2 d⟩
    rw [show q₂ = q' + 1 from Subtype.ext (hd.trans (Nat.add_assoc _ _ _).symm)]
    exact (coeffA_append_cons_succ_le p q' [] n).trans (ih (q₂ := q') rfl)

/-- Quantitative increment bound for appending a single entry `[q]` to a nonempty index `p`. -/
theorem coeffA_append_singleton_sub_le {p : List ℕ+} (hp : p ≠ []) (q : ℕ+) (n : ℕ) :
    coeffA (p ++ [q]) n - coeffA p n ≤
      ∑ j ∈ Finset.Ico 1 (n + 1), 1 / (j + 1 : ℝ) ^ (q : ℕ) := by
  have hred (a : ℕ+) (ps : List ℕ+) (m : ℕ) :
      coeffA (a :: ps ++ [q]) m - coeffA (a :: ps) m ≤
        coeffA (1 :: ps ++ [q]) m - coeffA (1 :: ps) m := by
    induction a using pnat_induction with
    | h1 => exact le_rfl
    | hsucc b ihb =>
      simp only [List.cons_append]
      rw [coeffA_cons_add_one, coeffA_cons_add_one, ← mul_sub]
      have hnn : 0 ≤ coeffA (b :: ps ++ [q]) m - coeffA (b :: ps) m :=
        sub_nonneg.mpr (coeffA_le_append_singleton (List.cons_ne_nil b ps) q m)
      exact (mul_le_of_le_one_left hnn
        (div_le_one_of_le₀ (by linarith) (by positivity))).trans ihb
  rcases p with _ | ⟨a, ps⟩
  · exact (hp rfl).elim
  · induction ps generalizing a n with
    | nil =>
      refine (hred a [] n).trans ?_
      rw [List.singleton_append, coeffA_one_cons (List.cons_ne_nil q []) n, coeffA_singleton_one]
      have hsum : (∑ j ∈ Finset.range (n + 1), coeffA [q] j) =
          1 + ∑ j ∈ Finset.Ico 1 (n + 1), 1 / (j + 1 : ℝ) ^ (q : ℕ) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
        simp [coeffA_singleton]
      rw [hsum, mul_add, mul_one, add_sub_cancel_left]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))
    | cons p₂ ps' ih =>
      refine (hred a (p₂ :: ps') n).trans ?_
      simp only [List.cons_append]
      rw [coeffA_one_cons (by simp), coeffA_one_cons (List.cons_ne_nil _ _),
        ← mul_sub, ← Finset.sum_sub_distrib]
      have hsum_le : (∑ j ∈ Finset.range (n + 1),
          (coeffA ((p₂ :: ps') ++ [q]) j - coeffA (p₂ :: ps') j)) ≤
          (n + 1 : ℝ) * ∑ i ∈ Finset.Ico 1 (n + 1), 1 / (i + 1 : ℝ) ^ (q : ℕ) :=
        (Finset.sum_le_sum fun j hj ↦ (ih j p₂ (List.cons_ne_nil _ _)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_right (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
            fun _ _ _ ↦ by positivity)).trans_eq (by simp)
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
        (by rw [← mul_assoc, one_div_mul_cancel (by positivity), one_mul])

private lemma eq_on_of_infPrefix_eq {k₁ k₂ : ℕ → ℕ+} {r : ℕ}
    (hpre : infPrefix k₁ r = infPrefix k₂ r) : ∀ i < r, k₁ i = k₂ i := fun i hi ↦ by
  have hget := congrArg (fun l : List ℕ+ ↦ l[i]?) hpre
  rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem?_eq_getElem (by simp [hi]),
    infPrefix_getElem, infPrefix_getElem] at hget
  exact Option.some.inj hget

private lemma infPrefix_append_eq {k : ℕ → ℕ+} {p : List ℕ+}
    (hpre : infPrefix k p.length = p) {s : ℕ} (hs : p.length ≤ s) :
    infPrefix k (s + 1) =
      p ++ k p.length :: List.ofFn fun i : Fin (s - p.length) ↦ k (p.length + 1 + i) := by
  refine List.ext_getElem? fun i ↦ ?_
  rcases lt_or_ge i (s + 1) with hi | hi
  · rw [List.getElem?_eq_getElem (by simp [hi]), infPrefix_getElem]
    rcases lt_or_ge i p.length with hip | hpi
    · rw [List.getElem?_append_left (by simp [hip]), List.getElem?_eq_getElem hip]
      have hget := congrArg (fun l : List ℕ+ ↦ l[i]?) hpre
      rwa [List.getElem?_eq_getElem (by simp [hip]), infPrefix_getElem,
        List.getElem?_eq_getElem hip] at hget
    · rw [List.getElem?_append_right (by simp [hpi])]
      cases hdiff : i - p.length with
      | zero => simp [show i = p.length by omega]
      | succ d => simp [show d < s - p.length by omega, show p.length + 1 + d = i by omega]
  · rw [List.getElem?_eq_none (by simp [hi]), List.getElem?_eq_none (by simp; omega)]

/-- Quantitative upper-side dyadic estimate: whenever `k` begins with a nonempty prefix `p`
followed by `q + 1`, `infCoeffA k n` exceeds `coeffA p n` by at most
`coeffA (p ++ [q]) n - coeffA p n ≤ ∑_{j=2}^{n+1} j^{-q}`. -/
theorem infCoeffA_sub_coeffA_le_dyadic {p : List ℕ+} (hp : p ≠ []) {k : ℕ → ℕ+}
    (hpre : infPrefix k p.length = p) {q : ℕ+} (hkq : k p.length = q + 1) (n : ℕ) :
    0 ≤ infCoeffA k n - coeffA p n ∧
      infCoeffA k n - coeffA p n ≤ coeffA (p ++ [q]) n - coeffA p n ∧
      coeffA (p ++ [q]) n - coeffA p n ≤
        ∑ j ∈ Finset.Ico 1 (n + 1), 1 / (j + 1 : ℝ) ^ (q : ℕ) := by
  have hlow : coeffA p n ≤ infCoeffA k n := by
    have hpre' : infPrefix k ((p.length - 1) + 1) = p := by
      rwa [Nat.sub_add_cancel (List.length_pos_of_ne_nil hp)]
    rw [← hpre']; exact coeffA_prefix_le_infCoeffA k (p.length - 1) n
  have hmid : infCoeffA k n ≤ coeffA (p ++ [q]) n := by
    refine le_of_tendsto (tendsto_coeffA_infPrefix k n)
      (eventually_atTop.mpr ⟨p.length, fun s hs ↦ ?_⟩)
    rw [infPrefix_append_eq hpre hs, hkq]
    exact coeffA_append_cons_succ_le p q _ n
  exact ⟨sub_nonneg.mpr hlow, sub_le_sub_right hmid _, coeffA_append_singleton_sub_le hp q n⟩

private lemma mem_Ioo_infPrefix_of_not_eventually_one {k₀ : ℕ → ℕ+}
    (hnot : ¬ ∃ R : ℕ, ∀ j ≥ R, k₀ j = 1) (r : ℕ) :
    binaryCoord k₀ ∈
      Set.Ioo (coeffA (infPrefix k₀ (r + 1)) 1)
        (coeffA (infPrefix k₀ (r + 1)) 1 + ((2 : ℝ)⁻¹) ^ infPartialSum k₀ (r + 1)) := by
  have hioc := (binaryCoord_mem_Ioc_infPrefix k₀ k₀ (r + 1)).mpr rfl
  refine ⟨hioc.1, lt_of_le_of_ne hioc.2 fun heq ↦ hnot ?_⟩
  have hsplit := binaryCoord_split_prefix k₀ (r + 1)
  have h1 : binaryCoord (fun m ↦ k₀ (r + 1 + m)) = 1 :=
    mul_left_cancel₀ (by positivity : ((2 : ℝ)⁻¹) ^ infPartialSum k₀ (r + 1) ≠ 0)
      (by linarith : _ = ((2 : ℝ)⁻¹) ^ infPartialSum k₀ (r + 1) * 1)
  have hfun := binaryCoord_injective (h1.trans binaryCoord_const_one.symm)
  exact ⟨r + 1, fun j hj ↦ by
    rw [show j = r + 1 + (j - (r + 1)) by omega]; exact congrFun hfun _⟩

private lemma infPrefix_eq_append_replicate_one {k₀ : ℕ → ℕ+} {m : ℕ} {p_last : ℕ+}
    (hm : k₀ m = p_last + 1) (htail : ∀ j ≥ m + 1, k₀ j = 1) (t : ℕ) :
    infPrefix k₀ (t + m + 1) = infPrefix k₀ m ++ [p_last + 1] ++ List.replicate t 1 := by
  have h := infPrefix_append_eq (k := k₀) (p := infPrefix k₀ m)
    (by rw [infPrefix_length]) (by simp : (infPrefix k₀ m).length ≤ t + m)
  rw [infPrefix_length, hm] at h
  rw [h, List.append_assoc, List.singleton_append]
  congr 2
  exact List.ext_getElem (by simp) fun i hi _ ↦ by
    simp only [List.getElem_ofFn, List.getElem_replicate]; exact htail _ (by omega)

private lemma infCoeffA_eq_coeffA_of_eventually_one {k₀ : ℕ → ℕ+} {m : ℕ} {p_last : ℕ+}
    (hm : k₀ m = p_last + 1) (htail : ∀ j ≥ m + 1, k₀ j = 1) (n : ℕ) :
    infCoeffA k₀ n = coeffA (infPrefix k₀ m ++ [p_last]) n :=
  tendsto_nhds_unique ((tendsto_coeffA_infPrefix k₀ n).comp (tendsto_add_atTop_nat m))
    ((tendsto_coeffA_tail_ones (infPrefix k₀ m) p_last n).congr fun t ↦ by
      rw [Function.comp_apply, infPrefix_eq_append_replicate_one hm htail t])

/-- On `halfPlaneD`, an eventually-one index `(p₁, ..., p_{r-1}, p_r + 1, 1, 1, ...)` has the
same shifted polylogarithm `infH` as its terminating finite index `finH (p₁, ..., p_r)`. -/
theorem infH_eq_finH_of_eventually_one {k₀ : ℕ → ℕ+} {m : ℕ} {p_last : ℕ+}
    (hm : k₀ m = p_last + 1) (htail : ∀ j ≥ m + 1, k₀ j = 1) :
    Set.EqOn (infH k₀) (finH (infPrefix k₀ m ++ [p_last])) halfPlaneD := fun z hz ↦
  tendsto_nhds_unique
    (((tendstoLocallyUniformlyOn_finH_infPrefix_halfPlaneD k₀).tendsto_at hz).comp
      (tendsto_add_atTop_nat m))
    (((tendstoLocallyUniformlyOn_finH_tail_ones_halfPlaneD (infPrefix k₀ m) p_last).tendsto_at
      hz).congr fun t ↦ by
      rw [Function.comp_apply, infPrefix_eq_append_replicate_one hm htail t])

private lemma eq_on_prefix_of_mem_lower_dyadic {k₀ : ℕ → ℕ+} {m : ℕ}
    (htail : ∀ j ≥ m + 1, k₀ j = 1) {R : ℕ} (hRm : m ≤ R) :
    coeffA (infPrefix k₀ (R + 1)) 1 < binaryCoord k₀ ∧
      ∀ b ∈ Set.Ioc (coeffA (infPrefix k₀ (R + 1)) 1) (binaryCoord k₀),
        b ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ i ≤ R, invBinaryCoord b i = k₀ i := by
  have hsplit := binaryCoord_split_prefix k₀ (R + 1)
  rw [show (fun t ↦ k₀ (R + 1 + t)) = fun _ ↦ 1 from funext fun t ↦ htail _ (by omega),
    binaryCoord_const_one, mul_one] at hsplit
  have hpow_pos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ infPartialSum k₀ (R + 1) := by positivity
  refine ⟨by linarith, fun b ⟨hlo, hhi⟩ ↦ ?_⟩
  have hb_ioc : b ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨(coeffA_pos (infPrefix_succ_ne_nil k₀ R) 1).trans hlo, hhi.trans (binaryCoord_le_one k₀)⟩
  have hpre := (binaryCoord_mem_Ioc_infPrefix k₀ (invBinaryCoord b) (R + 1)).mp <| by
    rw [binaryCoord_invBinaryCoord hb_ioc]; exact ⟨hlo, by linarith⟩
  exact ⟨hb_ioc, fun i hi ↦ eq_on_of_infPrefix_eq hpre i (Nat.lt_succ_of_le hi)⟩

private lemma mem_upper_dyadic_bound {p : List ℕ+} (hp : p ≠ []) (Q : ℕ) {b : ℝ}
    (hb1 : b ≤ 1) (hb_lo : coeffA p 1 < b)
    (hb_hi : b < coeffA p 1 + ((2 : ℝ)⁻¹) ^ (finPartialSum p p.length + (Q + 1))) (n : ℕ) :
    ∃ q' : ℕ+, Q + 1 ≤ (q' : ℕ) ∧ 0 ≤ infCoeffA (invBinaryCoord b) n - coeffA p n ∧
      infCoeffA (invBinaryCoord b) n - coeffA p n ≤ coeffA (p ++ [q']) n - coeffA p n ∧
      coeffA (p ++ [q']) n - coeffA p n ≤
        ∑ j ∈ Finset.Ico 1 (n + 1), 1 / (j + 1 : ℝ) ^ (q' : ℕ) := by
  have hpow_le : ((2 : ℝ)⁻¹) ^ (finPartialSum p p.length + (Q + 1)) ≤
      ((2 : ℝ)⁻¹) ^ finPartialSum p p.length :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_right _ _)
  have hb_ioc : b ∈ Set.Ioc (0 : ℝ) 1 := ⟨(coeffA_pos hp 1).trans hb_lo, hb1⟩
  set k := invBinaryCoord b
  have hk_b : binaryCoord k = b := binaryCoord_invBinaryCoord hb_ioc
  have hpre : infPrefix k p.length = p := (binaryCoord_mem_Ioc_cylinder p k).mp <| by
    rw [hk_b]; exact ⟨hb_lo, hb_hi.le.trans (by linarith)⟩
  have hsplit := binaryCoord_split_prefix k p.length
  rw [hk_b, hpre, ← finPartialSum_infPrefix k p.length p.length le_rfl, hpre,
    binaryCoord_eq_pow_mul_one_add] at hsplit
  have hpow_lt : ((2 : ℝ)⁻¹) ^ (finPartialSum p p.length + (k p.length : ℕ)) <
      ((2 : ℝ)⁻¹) ^ (finPartialSum p p.length + (Q + 1)) := by
    have h1 := mul_lt_mul_of_pos_left
      (lt_add_of_pos_right 1 (binaryCoord_pos fun j ↦ k (p.length + (j + 1))))
      (by positivity : (0 : ℝ) <
        ((2 : ℝ)⁻¹) ^ finPartialSum p p.length * ((2 : ℝ)⁻¹) ^ (k p.length : ℕ))
    simp only [Nat.add_zero] at hsplit; rw [pow_add]; linarith
  have hexp_lt : finPartialSum p p.length + (Q + 1) < finPartialSum p p.length + (k p.length : ℕ) :=
    (pow_lt_pow_iff_right_of_lt_one₀ (by positivity) (by norm_num)).mp hpow_lt
  let q' : ℕ+ := ⟨(k p.length : ℕ) - 1, by omega⟩
  have hkq' : k p.length = q' + 1 := Subtype.ext (Nat.sub_add_cancel (k p.length).2).symm
  exact ⟨q', by change Q + 1 ≤ (k p.length : ℕ) - 1; omega,
    infCoeffA_sub_coeffA_le_dyadic hp hpre hkq' n⟩

private lemma exists_eventually_one_data {k₀ : ℕ → ℕ+} (hev : ∃ R : ℕ, ∀ j ≥ R, k₀ j = 1)
    (hnotall : ¬ ∀ j : ℕ, k₀ j = 1) :
    ∃ (m : ℕ) (p_last : ℕ+), k₀ m = p_last + 1 ∧ ∀ j ≥ m + 1, k₀ j = 1 := by
  classical
  let R₀ := Nat.find hev
  have hR₀ : ∀ j ≥ R₀, k₀ j = 1 := Nat.find_spec hev
  have hR₀_pos : 0 < R₀ := Nat.pos_of_ne_zero fun h0 ↦ hnotall fun j ↦ hR₀ j (h0 ▸ Nat.zero_le j)
  let m := R₀ - 1
  have hm_eq : m + 1 = R₀ := Nat.sub_add_cancel hR₀_pos
  have hm_ne : k₀ m ≠ 1 := fun hm1 ↦ Nat.find_min hev (by omega : m < R₀) fun j hj ↦ by
    rcases eq_or_lt_of_le hj with rfl | hgt
    · exact hm1
    · exact hR₀ j (hm_eq ▸ hgt)
  have hm_ge2 : 2 ≤ (k₀ m : ℕ) := by
    have : 1 ≤ (k₀ m : ℕ) := (k₀ m).2
    have : (k₀ m : ℕ) ≠ 1 := fun h ↦ hm_ne (Subtype.ext h); omega
  refine ⟨m, ⟨(k₀ m : ℕ) - 1, Nat.sub_pos_of_lt (Nat.one_lt_two.trans_le hm_ge2)⟩,
    Subtype.ext (Nat.sub_add_cancel (k₀ m).2).symm, fun j hj ↦ hR₀ j (hm_eq ▸ hj)⟩

/-- Continuity of the limiting Taylor coefficient `b ↦ infCoeffA (invBinaryCoord b) n` on `(0, 1]`
for every degree `n : ℕ`. -/
theorem continuousOn_infCoeffA_invBinaryCoord (n : ℕ) :
    ContinuousOn (fun b : ℝ ↦ infCoeffA (invBinaryCoord b) n) (Set.Ioc 0 1) := by
  intro b₀ hb₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set k₀ := invBinaryCoord b₀
  have hk₀_b : binaryCoord k₀ = b₀ := binaryCoord_invBinaryCoord hb₀
  by_cases hev : ∃ R : ℕ, ∀ j ≥ R, k₀ j = 1
  · by_cases hall : ∀ j : ℕ, k₀ j = 1
    · obtain ⟨R, hR⟩ := exists_forall_abs_infCoeffA_sub_lt n hε
      have hsplit := binaryCoord_split_prefix k₀ (R + 1)
      rw [show (fun t ↦ k₀ (R + 1 + t)) = fun _ ↦ 1 from funext fun _ ↦ hall _,
        binaryCoord_const_one, mul_one, hk₀_b] at hsplit
      have hpow_pos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ infPartialSum k₀ (R + 1) := by positivity
      refine ⟨b₀ - coeffA (infPrefix k₀ (R + 1)) 1, by linarith, fun b hb hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hk₀_eq1 : b₀ = 1 :=
        hk₀_b.symm.trans ((congrArg binaryCoord (funext hall)).trans binaryCoord_const_one)
      have hpre := (binaryCoord_mem_Ioc_infPrefix k₀ (invBinaryCoord b) (R + 1)).mp <| by
        rw [binaryCoord_invBinaryCoord hb]
        exact ⟨by linarith [hdist.1], by linarith [hb.2, hk₀_eq1, hsplit]⟩
      exact hR R le_rfl (invBinaryCoord b) k₀ fun i hi ↦
        eq_on_of_infPrefix_eq hpre i (Nat.lt_succ_of_le hi)
    · obtain ⟨m, p_last, hm, htail⟩ := exists_eventually_one_data hev hall
      let p : List ℕ+ := infPrefix k₀ m ++ [p_last]
      have hp_ne : p ≠ [] := by simp [p]
      have hinf_eq : infCoeffA k₀ n = coeffA p n := infCoeffA_eq_coeffA_of_eventually_one hm htail n
      have hb₀_eq : b₀ = coeffA p 1 := hk₀_b ▸ (infCoeffA_one_eq_binaryCoord k₀).symm.trans
        (infCoeffA_eq_coeffA_of_eventually_one hm htail 1)
      obtain ⟨R, hR⟩ := exists_forall_abs_infCoeffA_sub_lt n hε
      obtain ⟨hlo_lt, hlow_side⟩ := eq_on_prefix_of_mem_lower_dyadic htail (le_max_right R m)
      have hsum_tendsto :
          Tendsto (fun q : ℕ ↦ ∑ j ∈ Finset.Ico 1 (n + 1), 1 / (j + 1 : ℝ) ^ (q + 1))
            atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ _ ∈ Finset.Ico 1 (n + 1), (0 : ℝ) by simp]
        refine tendsto_finsetSum _ fun j hj ↦ ?_
        have hlt : (1 : ℝ) < (j + 1 : ℝ) := by
          exact_mod_cast Nat.succ_lt_succ (Finset.mem_Ico.mp hj).1
        refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ hlt)).comp (tendsto_add_atTop_nat 1)).congr fun q ↦ by
          simp [one_div, inv_pow]
      obtain ⟨Q, hQ⟩ := eventually_atTop.mp (hsum_tendsto.eventually (Iio_mem_nhds hε))
      let a_lo : ℝ := coeffA (infPrefix k₀ (max R m + 1)) 1
      let a_hi : ℝ := coeffA p 1 + ((2 : ℝ)⁻¹) ^ (finPartialSum p p.length + (Q + 1))
      refine ⟨min (b₀ - a_lo) (a_hi - b₀),
        lt_min (sub_pos.mpr (hk₀_b ▸ hlo_lt))
          (sub_pos.mpr (hb₀_eq ▸ lt_add_of_pos_right _ (by positivity))),
        fun b hb hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hmin1 : a_lo < b := by linarith [hdist.1, min_le_left (b₀ - a_lo) (a_hi - b₀)]
      have hmin2 : b < a_hi := by linarith [hdist.2, min_le_right (b₀ - a_lo) (a_hi - b₀)]
      rcases le_or_gt b b₀ with hle | hgt
      · exact hR (max R m) (le_max_left R m) (invBinaryCoord b) k₀
          (hlow_side b ⟨hmin1, hk₀_b.symm ▸ hle⟩).2
      · obtain ⟨q', hq', h0, hmid, htail_b⟩ :=
          mem_upper_dyadic_bound hp_ne Q hb.2 (hb₀_eq ▸ hgt) hmin2 n
        have hpow_mono :
            (∑ j ∈ Finset.Ico 1 (n + 1), 1 / (j + 1 : ℝ) ^ (q' : ℕ)) ≤
              ∑ j ∈ Finset.Ico 1 (n + 1), 1 / (j + 1 : ℝ) ^ (Q + 1) :=
          Finset.sum_le_sum fun j hj ↦ one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by exact_mod_cast (Finset.mem_Ico.mp hj).1.trans (Nat.le_succ j))
              hq')
        rw [Real.dist_eq, hinf_eq, abs_of_nonneg h0]
        exact (hmid.trans htail_b).trans_lt (hpow_mono.trans_lt (hQ Q le_rfl))
  · obtain ⟨R, hR⟩ := exists_forall_abs_infCoeffA_sub_lt n hε
    have hb₀_ioo := mem_Ioo_infPrefix_of_not_eventually_one hev R
    rw [hk₀_b] at hb₀_ioo
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp isOpen_Ioo b₀ hb₀_ioo
    refine ⟨δ, hδ_pos, fun b hb hdist ↦ ?_⟩
    have hpre := (binaryCoord_mem_Ioc_infPrefix k₀ (invBinaryCoord b) (R + 1)).mp <| by
      rw [binaryCoord_invBinaryCoord hb]
      exact Ioo_subset_Ioc_self (hδ (by simpa [Metric.mem_ball] using hdist))
    exact hR R le_rfl (invBinaryCoord b) k₀ fun i hi ↦
      eq_on_of_infPrefix_eq hpre i (Nat.lt_succ_of_le hi)

/-- On `BinaryIndex`, `x ↦ infCoeffA x.val n` is continuous for every `n : ℕ`. -/
theorem continuous_infCoeffA_binaryIndex (n : ℕ) :
    Continuous (fun x : BinaryIndex ↦ infCoeffA x.val n) := by
  have hcont : Continuous (fun b : Set.Ioc (0 : ℝ) 1 ↦ infCoeffA (invBinaryCoord (b : ℝ)) n) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_infCoeffA_invBinaryCoord n)
  rw [show (fun x : BinaryIndex ↦ infCoeffA x.val n) =
      (fun b : Set.Ioc (0 : ℝ) 1 ↦ infCoeffA (invBinaryCoord (b : ℝ)) n) ∘
        BinaryIndex.homeomorphIoc from funext fun x ↦ by simp [invBinaryCoord_binaryCoord]]
  exact hcont.comp BinaryIndex.homeomorphIoc.continuous

end CoefficientContinuity

/-! ### Locally Uniform Convergence and Joint Continuity on `(0, 1] × D` -/

section HalfPlaneContinuity

private lemma norm_infH_le_of_re_le_one_sub {k : ℕ → ℕ+} {z : ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hz : z.re ≤ 1 - ε) : ‖infH k z‖ ≤ ε⁻¹ :=
  le_of_tendsto
    (tendsto_norm.comp ((tendstoLocallyUniformlyOn_finH_infPrefix_halfPlaneD k).tendsto_at
      (mem_halfPlaneD_iff.mpr (by linarith))))
    (Eventually.of_forall fun _ ↦ norm_finH_le_of_re_le_one_sub hε0 hε1 hz)

/-- Every family `i ↦ infH (seq i)` is locally bounded on the left half-plane `halfPlaneD`. -/
theorem isLocallyBoundedOn_infH_halfPlaneD {ι : Type*} (seq : ι → (ℕ → ℕ+)) :
    TauCeti.IsLocallyBoundedOn (fun i ↦ infH (seq i)) halfPlaneD := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hKsub hKcpt
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, fun _ _ h ↦ h.elim⟩
  · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hKcpt.exists_isMaxOn hKne Complex.continuous_re.continuousOn
    have hz₀_lt : z₀.re < 1 := mem_halfPlaneD_iff.mp (hKsub hz₀_mem)
    refine ⟨(min (1 / 2) (1 - z₀.re))⁻¹, fun i z hz ↦ norm_infH_le_of_re_le_one_sub
      (lt_min (by norm_num) (by linarith)) ((min_le_left _ _).trans_lt (by norm_num)) ?_⟩
    have hzre : z.re ≤ z₀.re := hz₀_max hz
    linarith [hzre, min_le_right (1 / 2 : ℝ) (1 - z₀.re)]

private lemma isPreconnected_halfPlaneD' : IsPreconnected halfPlaneD :=
  (show Convex ℝ halfPlaneD from fun x hx y hy a b ha hb hab ↦ by
    rw [mem_halfPlaneD_iff] at hx hy ⊢
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hy
    · linarith [mul_lt_mul_of_pos_left hx ha_pos, mul_le_of_le_one_right hb hy.le]).isPreconnected

private lemma accPt_zero_unitDiscU' : AccPt (0 : ℂ) (𝓟 unitDiscU) := by
  rw [accPt_iff_nhds]; intro U hU
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp hU
  have hz_pos : 0 < min (r / 2) (1 / 2) := lt_min (half_pos hr0) (by norm_num)
  have hnorm : ‖((min (r / 2) (1 / 2) : ℝ) : ℂ)‖ = min (r / 2) (1 / 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
  refine ⟨(min (r / 2) (1 / 2) : ℝ), ⟨hr (Metric.mem_ball.mpr ?_), mem_unitDiscU_iff.mpr ?_⟩,
    Complex.ofReal_ne_zero.mpr hz_pos.ne'⟩
  · rw [dist_zero_right, hnorm]; exact (min_le_left _ _).trans_lt (half_lt_self hr0)
  · rw [hnorm]; exact (min_le_right _ _).trans_lt (by norm_num)

/-- For every `b₀ ∈ (0, 1]`, `infH (invBinaryCoord b)` converges locally uniformly on `halfPlaneD`
to `infH (invBinaryCoord b₀)` as `b → b₀` within `(0, 1]`. -/
theorem tendstoLocallyUniformlyOn_infH_invBinaryCoord (b₀ : ℝ) (hb₀ : b₀ ∈ Set.Ioc (0 : ℝ) 1) :
    TendstoLocallyUniformlyOn (fun b ↦ infH (invBinaryCoord b))
      (infH (invBinaryCoord b₀)) (𝓝[Set.Ioc (0 : ℝ) 1] b₀) halfPlaneD := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_halfPlaneD]
  intro K hKsub hKcpt
  rw [tendstoUniformlyOn_iff_seq_tendstoUniformlyOn]
  intro u hu
  have hpoint : ∀ z ∈ unitDiscU,
      Tendsto (fun n ↦ infH (invBinaryCoord (u n)) z) atTop
        (𝓝 (infH (invBinaryCoord b₀) z)) := fun z hz ↦ by
    simp_rw [infH_eq_tsum_ball _ hz]
    refine tendsto_tsum_of_dominated_convergence
      (summable_geometric_of_lt_one (norm_nonneg z) (mem_unitDiscU_iff.mp hz))
      (fun m ↦ (Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((continuousOn_infCoeffA_invBinaryCoord m b₀ hb₀).tendsto.comp hu)).mul
          tendsto_const_nhds)
      (Eventually.of_forall fun n m ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (infCoeffA_pos _ _).le]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (infCoeffA_le_one _ _)
  obtain ⟨q, hq, hAq, hconv⟩ := TauCeti.vitali_of_tendsto isOpen_halfPlaneD
    isPreconnected_halfPlaneD' (fun n ↦ differentiableOn_infH_halfPlaneD (invBinaryCoord (u n)))
    (isLocallyBoundedOn_infH_halfPlaneD (fun n ↦ invBinaryCoord (u n))) unitDiscU_subset_halfPlaneD
    (mem_halfPlaneD_iff.mpr (by simp)) accPt_zero_unitDiscU' hpoint
  have hEq : halfPlaneD.EqOn q (infH (invBinaryCoord b₀)) :=
    (hq.analyticOnNhd isOpen_halfPlaneD).eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_infH_halfPlaneD (invBinaryCoord b₀)) isPreconnected_halfPlaneD'
      (mem_halfPlaneD_iff.mpr (by simp))
      ((accPt_iff_frequently_nhdsNE.mp accPt_zero_unitDiscU').mono fun z hz ↦ hAq hz)
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_halfPlaneD).mp
    (hconv.congr_right hEq) K hKsub hKcpt

/-- Joint continuity of `(b, z) ↦ infH (invBinaryCoord b) z` on `(0, 1] × \mathcal{D}`. -/
theorem continuousOn_infH_binary_halfPlaneD :
    ContinuousOn (fun p : ℝ × ℂ ↦ infH (invBinaryCoord p.1) p.2)
      (Set.Ioc (0 : ℝ) 1 ×ˢ halfPlaneD) := by
  rintro ⟨b₀, z₀⟩ ⟨hb₀, hz₀⟩
  rw [ContinuousWithinAt, nhdsWithin_prod_eq, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hV₁⟩ := Metric.continuousAt_iff.mp
    ((differentiableOn_infH_halfPlaneD (invBinaryCoord b₀)).continuousOn.continuousAt
      (isOpen_halfPlaneD.mem_nhds hz₀)) (ε / 2) (half_pos hε)
  obtain ⟨V₂, hV₂_mem, hU_ev⟩ := tendstoLocallyUniformlyOn_infH_invBinaryCoord b₀ hb₀
    {q : ℂ × ℂ | dist q.1 q.2 < ε / 2}
    (Metric.mem_uniformity_dist.mpr ⟨ε / 2, half_pos hε, fun {a b} h ↦ h⟩) z₀ hz₀
  refine Filter.mem_prod_iff.mpr ⟨_, hU_ev, Metric.ball z₀ δ₁ ∩ V₂,
    Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hδ₁)) hV₂_mem, ?_⟩
  rintro ⟨b, z⟩ ⟨hb_mem, hz₁, hz₂⟩
  calc dist (infH (invBinaryCoord b) z) (infH (invBinaryCoord b₀) z₀)
      ≤ dist (infH (invBinaryCoord b₀) z) (infH (invBinaryCoord b) z) +
          dist (infH (invBinaryCoord b₀) z) (infH (invBinaryCoord b₀) z₀) := by
        rw [dist_comm (infH (invBinaryCoord b₀) z)]; exact dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hb_mem z hz₂) (hV₁ hz₁)
    _ = ε := add_halves ε

end HalfPlaneContinuity

/-! ### Boundary Extension to `omegaParamSet` (`\Omega`) -/

section OmegaContinuity

/-- The unit-circle boundary parameter domain
$\Omega = \bigl((0, 1] \times (S^1 \setminus \{1\})\bigr) \cup
\bigl((0, 1/2) \times \{1\}\bigr)$. -/
def omegaParamSet : Set (ℝ × ℂ) :=
  (Set.Ioc (0 : ℝ) 1 ×ˢ (unitCircleSet \ {1})) ∪ (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ {1})

/-- Unapplied definitional characterization of `omegaParamSet`. -/
theorem omegaParamSet_def : omegaParamSet =
    (Set.Ioc (0 : ℝ) 1 ×ˢ (unitCircleSet \ {1})) ∪ (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ {1}) := by
  rw [omegaParamSet]

/-- Membership characterization for `omegaParamSet`. -/
@[simp, grind =]
theorem mem_omegaParamSet_iff {p : ℝ × ℂ} :
    p ∈ omegaParamSet ↔
      (p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ p.2 ∈ unitCircleSet \ {1}) ∨
        (p.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ p.2 = 1) := by
  rw [omegaParamSet_def, Set.mem_union, Set.mem_prod, Set.mem_prod, Set.mem_singleton_iff]

/-- For a nonempty finite index `p` with `2 ≤ p.head`, the sequence `coeffA p` has sum
`MultipleZeta.multipleZetaStar (p.map PNat.val)`. -/
theorem hasSum_coeffA_one_of_head_ge_two {p : List ℕ+} (hp : p ≠ [])
    (hp2 : 2 ≤ (p.head hp : ℕ)) :
    HasSum (coeffA p) (MultipleZeta.multipleZetaStar (p.map PNat.val)) := by
  have hsum_A : Summable (coeffA p) :=
    summable_of_sum_range_le (c := MultipleZeta.multipleZetaStar (p.map PNat.val))
      (coeffA_nonneg p) fun N ↦ by
      have hps : ∑ n ∈ Finset.range N, coeffA p n = (partialStarSum p 1 N).re := by
        simp [partialStarSum_def]
      rw [hps, partialStarSum_one_eq_unsignedHarmonicStar hp N]
      exact MultipleZeta.unsignedHarmonicStar_le_multipleZetaStar
        (pnat_map_ge_one p) (pnat_map_head_ge_two hp hp2) N
  have ht1 : Tendsto (fun N ↦ MultipleZeta.unsignedHarmonicStar N (p.map PNat.val))
      atTop (𝓝 (∑' n, coeffA p n)) :=
    hsum_A.hasSum.tendsto_sum_nat.congr fun N ↦ by
      rw [← partialStarSum_one_eq_unsignedHarmonicStar hp N, partialStarSum_def]; simp
  rw [← tendsto_nhds_unique ht1 (MultipleZeta.tendsto_unsignedHarmonicStar
    (pnat_map_ge_one p) (pnat_map_head_ge_two hp hp2))]
  exact hsum_A.hasSum

/-- For a nonempty finite index `p` with `2 ≤ p.head`, `coeffA p` is summable. -/
theorem summable_coeffA_of_head_ge_two {p : List ℕ+} (hp : p ≠ [])
    (hp2 : 2 ≤ (p.head hp : ℕ)) : Summable (coeffA p) :=
  (hasSum_coeffA_one_of_head_ge_two hp hp2).summable

private lemma sum_range_infCoeffA_le_of_mem_admInfSet {k : ℕ → ℕ+} (hk : k ∈ admInfSet) {L : ℝ}
    (hL : Tendsto (fun r ↦ MultipleZeta.multipleZetaStar ((infPrefix k (r + 1)).map PNat.val))
      atTop (𝓝 L))
    (N : ℕ) : ∑ n ∈ Finset.range N, infCoeffA k n ≤ L := by
  have hk0 : 2 ≤ (k 0 : ℕ) := (mem_admInfSet_iff.mp hk).1
  refine le_of_tendsto (tendsto_finsetSum _ fun n _ ↦ tendsto_coeffA_infPrefix k n)
    (Eventually.of_forall fun r ↦ ?_)
  have hps : ∑ n ∈ Finset.range N, coeffA (infPrefix k (r + 1)) n =
      MultipleZeta.unsignedHarmonicStar N ((infPrefix k (r + 1)).map PNat.val) := by
    rw [← partialStarSum_one_eq_unsignedHarmonicStar (infPrefix_succ_ne_nil k r) N]
    simp [partialStarSum_def]
  have hhead : 2 ≤ ((infPrefix k (r + 1)).head (infPrefix_succ_ne_nil k r) : ℕ) := by
    simp [infPrefix_def, hk0]
  rw [hps]
  exact (MultipleZeta.unsignedHarmonicStar_le_multipleZetaStar
    (pnat_map_ge_one _) (pnat_map_head_ge_two _ hhead) N).trans
    (ge_of_tendsto hL (eventually_atTop.mpr ⟨r, fun _ hs ↦
      monotone_multipleZetaStar_infPrefix k hk0 hs⟩))

/-- For every admissible infinite index `k ∈ admInfSet`, the limiting coefficient sequence
`infCoeffA k` is summable. -/
theorem summable_infCoeffA_of_mem_admInfSet {k : ℕ → ℕ+} (hk : k ∈ admInfSet) :
    Summable (infCoeffA k) := by
  obtain ⟨L, _, hL, _⟩ := tendsto_multipleZetaStar_infPrefix_of_mem_admInfSet hk
  exact summable_of_sum_range_le (c := L) (fun n ↦ (infCoeffA_pos k n).le)
    (sum_range_infCoeffA_le_of_mem_admInfSet hk hL)

/-- On the closed unit disc `closedUnitDisc`, for every `k ∈ admInfSet` the series
`∑' n, (infCoeffA k n : ℂ) * z ^ n` has sum `infH k z`. -/
theorem hasSum_infH_of_mem_admInfSet_of_mem_closedUnitDisc {k : ℕ → ℕ+}
    (hk : k ∈ admInfSet) {z : ℂ} (hz : z ∈ closedUnitDisc) :
    HasSum (fun n : ℕ ↦ (infCoeffA k n : ℂ) * z ^ n) (infH k z) := by
  have hz_le : ‖z‖ ≤ 1 := mem_closedUnitDisc_iff.mp hz
  have hsum_inf : Summable (infCoeffA k) := summable_infCoeffA_of_mem_admInfSet hk
  have hsum_z : Summable fun n : ℕ ↦ (infCoeffA k n : ℂ) * z ^ n :=
    (hsum_inf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (infCoeffA_pos k n).le]
      exact mul_le_of_le_one_right (infCoeffA_pos k n).le
        (pow_le_one₀ (norm_nonneg _) hz_le)).of_norm
  rcases lt_or_eq_of_le hz_le with hz_lt | hz_eq
  · exact hasSum_infH_ball k (mem_unitDiscU_iff.mpr hz_lt)
  · by_cases hz1 : z = 1
    · subst hz1
      obtain ⟨L, _, hL_tend, hinf_1⟩ := tendsto_multipleZetaStar_infPrefix_of_mem_admInfSet hk
      have hk0 : 2 ≤ (k 0 : ℕ) := (mem_admInfSet_iff.mp hk).1
      have htsum_eq : ∑' n : ℕ, infCoeffA k n = L := by
        refine le_antisymm
          (Real.tsum_le_of_sum_range_le (fun n ↦ (infCoeffA_pos k n).le)
            (sum_range_infCoeffA_le_of_mem_admInfSet hk hL_tend))
          (le_of_tendsto hL_tend (Eventually.of_forall fun r ↦ ?_))
        have hhead : 2 ≤ ((infPrefix k (r + 1)).head (infPrefix_succ_ne_nil k r) : ℕ) := by
          simp [infPrefix_def, hk0]
        have hhs := hasSum_coeffA_one_of_head_ge_two (infPrefix_succ_ne_nil k r) hhead
        rw [← hhs.tsum_eq]
        exact hhs.summable.tsum_le_tsum (fun n ↦ coeffA_prefix_le_infCoeffA k r n) hsum_inf
      have hval : (∑' n : ℕ, (infCoeffA k n : ℂ) * (1 : ℂ) ^ n) = infH k 1 := by
        simp only [one_pow, mul_one, ← Complex.ofReal_tsum, htsum_eq, hinf_1]
      exact hval ▸ hsum_z.hasSum
    · have hzD : z ∈ halfPlaneD :=
        unitCircleSet_sub_one_subset_halfPlaneD ⟨mem_unitCircleSet_iff.mpr hz_eq, hz1⟩
      let r : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
      have hr0 (m : ℕ) : 0 ≤ r m := sub_nonneg.mpr ((div_le_one (by positivity)).2 (by linarith))
      have hr1 (m : ℕ) : r m < 1 := sub_lt_self 1 (by positivity)
      have hr_tend : Tendsto r atTop (𝓝 1) := by
        simpa [r] using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hz_rad : Tendsto (fun m ↦ (r m : ℂ) * z) atTop (𝓝 z) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend).mul
          tendsto_const_nhds
      have ht_infH : Tendsto (fun m ↦ infH k ((r m : ℂ) * z)) atTop (𝓝 (infH k z)) :=
        ((differentiableOn_infH_halfPlaneD k).continuousOn.continuousAt
          (isOpen_halfPlaneD.mem_nhds hzD)).tendsto.comp hz_rad
      have ht_tsum : Tendsto (fun m ↦ infH k ((r m : ℂ) * z)) atTop
          (𝓝 (∑' n : ℕ, (infCoeffA k n : ℂ) * z ^ n)) := by
        have heq : (fun m ↦ infH k ((r m : ℂ) * z)) =
            fun m ↦ ∑' n : ℕ, (infCoeffA k n : ℂ) * ((r m : ℂ) * z) ^ n := funext fun m ↦
          infH_eq_tsum_ball k (mem_unitDiscU_iff.mpr (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr0 m), hz_eq, mul_one]
            exact hr1 m))
        rw [heq]
        refine tendsto_tsum_of_dominated_convergence hsum_inf
          (fun n ↦ by simpa using tendsto_const_nhds.mul (hz_rad.pow n))
          (Eventually.of_forall fun m n ↦ ?_)
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (infCoeffA_pos k n).le, Complex.norm_real,
          Real.norm_of_nonneg (hr0 m), hz_eq, mul_one]
        exact mul_le_of_le_one_right (infCoeffA_pos k n).le (pow_le_one₀ (hr0 m) (hr1 m).le)
      rw [tendsto_nhds_unique ht_infH ht_tsum]
      exact hsum_z.hasSum

/-- On `closedUnitDisc`, for every `k ∈ admInfSet`, `infH k z` equals
`∑' n, (infCoeffA k n : ℂ) * z ^ n`. -/
theorem infH_eq_tsum_of_mem_admInfSet_of_mem_closedUnitDisc {k : ℕ → ℕ+}
    (hk : k ∈ admInfSet) {z : ℂ} (hz : z ∈ closedUnitDisc) :
    infH k z = ∑' n : ℕ, (infCoeffA k n : ℂ) * z ^ n :=
  (hasSum_infH_of_mem_admInfSet_of_mem_closedUnitDisc hk hz).tsum_eq.symm

private lemma exists_summable_majorant_near {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ u ∈ 𝓝 b₀, u ⊆ Set.Ioo (0 : ℝ) (1 / 2) ∧ ∃ M : ℕ → ℝ, Summable M ∧
      ∀ b ∈ u, ∀ n : ℕ, infCoeffA (invBinaryCoord b) n ≤ M n := by
  have hb₀_ioc : b₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hb₀.1, hb₀.2.le.trans (by norm_num)⟩
  set k₀ := invBinaryCoord b₀
  have hk₀_b : binaryCoord k₀ = b₀ := binaryCoord_invBinaryCoord hb₀_ioc
  have hk₀_adm : k₀ ∈ admInfSet := (binaryCoord_lt_one_half_iff k₀).mp (hk₀_b.symm ▸ hb₀.2)
  have hk₀_0 : 2 ≤ (k₀ 0 : ℕ) := (mem_admInfSet_iff.mp hk₀_adm).1
  by_cases hev : ∃ R : ℕ, ∀ j ≥ R, k₀ j = 1
  · have hnotall : ¬ ∀ j : ℕ, k₀ j = 1 := fun h ↦ by
      have : (k₀ 0 : ℕ) = 1 := congrArg PNat.val (h 0); omega
    obtain ⟨m, p_last, hm, htail⟩ := exists_eventually_one_data hev hnotall
    let p : List ℕ+ := infPrefix k₀ m ++ [p_last]
    have hp_ne : p ≠ [] := by simp [p]
    have hb₀_eq : b₀ = coeffA p 1 := hk₀_b ▸ (infCoeffA_one_eq_binaryCoord k₀).symm.trans
      (infCoeffA_eq_coeffA_of_eventually_one hm htail 1)
    have hp_head2 : 2 ≤ (p.head hp_ne : ℕ) := by
      rcases m with _ | _
      · have hne2 : (k₀ 0 : ℕ) ≠ 2 := fun h2 ↦ (mem_admInfSet_iff.mp hk₀_adm).2 <|
          funext fun j ↦ by cases j with
          | zero => rw [twoOnesInf_zero]; exact Subtype.ext h2
          | succ j' => simpa using htail (j' + 1) (by omega)
        have : (p_last : ℕ) + 1 = (k₀ 0 : ℕ) := congrArg PNat.val hm.symm
        simp only [p, infPrefix_zero, List.nil_append, List.head_cons]; omega
      · have h0 : p[0]'(by simp [p]) = k₀ 0 := by simp [p, List.getElem_append_left]
        rw [List.head_eq_getElem, h0]; exact hk₀_0
    have hp1_head2 : 2 ≤ ((p ++ [1]).head (by simp) : ℕ) := by
      rcases p with _ | ⟨a, _⟩ <;> simp_all
    obtain ⟨hlo_lt, hlow_side⟩ := eq_on_prefix_of_mem_lower_dyadic htail le_rfl
    let a_lo : ℝ := coeffA (infPrefix k₀ (m + 1)) 1
    let a_hi : ℝ := coeffA p 1 + ((2 : ℝ)⁻¹) ^ (finPartialSum p p.length + 1)
    have hu_nhds : Set.Ioo a_lo a_hi ∩ Set.Ioo 0 (1 / 2) ∈ 𝓝 b₀ :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds ⟨hk₀_b ▸ hlo_lt,
        hb₀_eq ▸ lt_add_of_pos_right _ (by positivity)⟩) (isOpen_Ioo.mem_nhds hb₀)
    refine ⟨_, hu_nhds, Set.inter_subset_right, coeffA (p ++ [1]),
      summable_coeffA_of_head_ge_two (by simp) hp1_head2, fun b ⟨⟨hb_lo, hb_hi⟩, hb_oo⟩ n ↦ ?_⟩
    rcases le_or_gt b b₀ with hle | hgt
    · have heq := (hlow_side b ⟨hb_lo, hk₀_b.symm ▸ hle⟩).2
      have hkm : invBinaryCoord b (infPrefix k₀ m).length = p_last + 1 := by
        simpa [infPrefix_length] using (heq m le_rfl).trans hm
      have hpre_m : infPrefix (invBinaryCoord b) (infPrefix k₀ m).length = infPrefix k₀ m :=
        List.ext_getElem (by simp) fun i hi _ ↦ by
          simp only [infPrefix_length] at hi; simp [infPrefix_getElem, heq i hi.le]
      refine le_of_tendsto (tendsto_coeffA_infPrefix (invBinaryCoord b) n)
        (eventually_atTop.mpr ⟨m, fun r hr ↦ ?_⟩)
      rw [infPrefix_append_eq hpre_m (by simpa [infPrefix_length] using hr), hkm]
      exact (coeffA_append_cons_succ_le (infPrefix k₀ m) p_last _ n).trans
        (coeffA_le_append_singleton hp_ne 1 n)
    · obtain ⟨q', _, _, hmid, _⟩ :=
        mem_upper_dyadic_bound hp_ne 0 (hb_oo.2.le.trans (by norm_num)) (hb₀_eq ▸ hgt) hb_hi n
      exact (by linarith : infCoeffA (invBinaryCoord b) n ≤ coeffA (p ++ [q']) n).trans
        (coeffA_append_singleton_antitone p n q'.2)
  · have hex : ∃ s : ℕ, 2 ≤ (k₀ (s + 1) : ℕ) := by
      by_contra hno; push Not at hno
      refine hev ⟨1, fun j hj ↦ Subtype.ext ?_⟩
      have hlt : (k₀ j : ℕ) < 2 := by simpa [Nat.sub_add_cancel hj] using hno (j - 1)
      have hpos : 1 ≤ (k₀ j : ℕ) := (k₀ j).2; exact show (k₀ j : ℕ) = 1 by omega
    obtain ⟨s, hs2⟩ := hex
    let q : ℕ+ := ⟨(k₀ (s + 1) : ℕ) - 1, Nat.sub_pos_of_lt (Nat.one_lt_two.trans_le hs2)⟩
    let M_list : List ℕ+ := infPrefix k₀ (s + 1) ++ [q]
    have hM_head2 : 2 ≤ (M_list.head (by simp [M_list]) : ℕ) := by
      have h0 : M_list[0]'(by simp [M_list]) = k₀ 0 := by simp [M_list, List.getElem_append_left]
      rw [List.head_eq_getElem, h0]; exact hk₀_0
    have hb₀_ioo := mem_Ioo_infPrefix_of_not_eventually_one hev (s + 1)
    rw [hk₀_b] at hb₀_ioo
    refine ⟨_, Filter.inter_mem (isOpen_Ioo.mem_nhds hb₀_ioo) (isOpen_Ioo.mem_nhds hb₀),
      Set.inter_subset_right, coeffA M_list,
      summable_coeffA_of_head_ge_two (by simp [M_list]) hM_head2,
      fun b ⟨hb_ioo, hb_oo⟩ n ↦ ?_⟩
    have hb_ioc : b ∈ Set.Ioc (0 : ℝ) 1 := ⟨hb_oo.1, hb_oo.2.le.trans (by norm_num)⟩
    have heq := eq_on_of_infPrefix_eq
      ((binaryCoord_mem_Ioc_infPrefix k₀ (invBinaryCoord b) (s + 2)).mp
        (by rw [binaryCoord_invBinaryCoord hb_ioc]; exact Ioo_subset_Ioc_self hb_ioo))
    have hpre_s1 : infPrefix (invBinaryCoord b) (infPrefix k₀ (s + 1)).length =
        infPrefix k₀ (s + 1) :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        simp only [infPrefix_length] at hi; simp [infPrefix_getElem, heq i (by omega)]
    have hkq : invBinaryCoord b (infPrefix k₀ (s + 1)).length = q + 1 := by
      simpa [infPrefix_length] using (heq (s + 1) (Nat.lt_succ_self _)).trans
        (Subtype.ext (Nat.sub_add_cancel (k₀ (s + 1)).2).symm)
    linarith [(infCoeffA_sub_coeffA_le_dyadic (infPrefix_succ_ne_nil k₀ s) hpre_s1 hkq n).2.1]

/-- Joint continuity of `(b, z) ↦ infH (invBinaryCoord b) z` on `omegaParamSet`. -/
theorem continuousOn_infH_binary_omegaParamSet :
    ContinuousOn (fun p : ℝ × ℂ ↦ infH (invBinaryCoord p.1) p.2) omegaParamSet := by
  have hp_norm {p : ℝ × ℂ} (hp : p ∈ omegaParamSet) : ‖p.2‖ ≤ 1 := by
    rcases mem_omegaParamSet_iff.mp hp with ⟨_, hz⟩ | ⟨_, hz⟩
    · exact (mem_unitCircleSet_iff.mp hz.1).le
    · simp [hz]
  rintro ⟨b₀, z₀⟩ hp₀
  rcases mem_omegaParamSet_iff.mp hp₀ with ⟨hb₀, hz₀⟩ | ⟨hb₀, rfl⟩
  · have hjoint := continuousOn_infH_binary_halfPlaneD (b₀, z₀)
      ⟨hb₀, unitCircleSet_sub_one_subset_halfPlaneD hz₀⟩
    have hW_mem : {p : ℝ × ℂ | p.2 ≠ 1} ∈ 𝓝 (b₀, z₀) :=
      (isOpen_ne.preimage continuous_snd).mem_nhds hz₀.2
    have hsub : omegaParamSet ∩ {p : ℝ × ℂ | p.2 ≠ 1} ⊆ Set.Ioc (0 : ℝ) 1 ×ˢ halfPlaneD := by
      rintro ⟨b, z⟩ ⟨hp, hne⟩
      rcases mem_omegaParamSet_iff.mp hp with ⟨hb, hz⟩ | ⟨_, rfl⟩
      · exact ⟨hb, unitCircleSet_sub_one_subset_halfPlaneD hz⟩
      · exact absurd rfl hne
    have hcont_inter : ContinuousWithinAt (fun p : ℝ × ℂ ↦ infH (invBinaryCoord p.1) p.2)
        (omegaParamSet ∩ {p : ℝ × ℂ | p.2 ≠ 1}) (b₀, z₀) := hjoint.mono hsub
    rwa [ContinuousWithinAt, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hW_mem)] at hcont_inter
  · obtain ⟨u, hu_nhds, hu_sub, M, hM_sum, hM_bound⟩ := exists_summable_majorant_near hb₀
    have hU_mem : u ×ˢ (Set.univ : Set ℂ) ∈ 𝓝 (b₀, (1 : ℂ)) := prod_mem_nhds hu_nhds univ_mem
    have hlim :
        Tendsto (fun p : ℝ × ℂ ↦ ∑' n : ℕ, (infCoeffA (invBinaryCoord p.1) n : ℂ) * p.2 ^ n)
          (𝓝[omegaParamSet ∩ (u ×ˢ Set.univ)] (b₀, (1 : ℂ)))
          (𝓝 (∑' n : ℕ, (infCoeffA (invBinaryCoord b₀) n : ℂ) * (1 : ℂ) ^ n)) := by
      refine tendsto_tsum_of_dominated_convergence hM_sum (fun n ↦ ?_) ?_
      · have hcont_b : ContinuousAt (fun b : ℝ ↦ infCoeffA (invBinaryCoord b) n) b₀ :=
          (continuousOn_infCoeffA_invBinaryCoord n).continuousAt
            (mem_of_superset hu_nhds fun b hb ↦
              ⟨(hu_sub hb).1, (hu_sub hb).2.le.trans (by norm_num)⟩)
        exact (((Complex.continuous_ofReal.continuousAt.comp hcont_b).comp
          (continuousAt_fst (p := (b₀, (1 : ℂ))))).mul
            (continuousAt_snd.pow n)).tendsto.mono_left nhdsWithin_le_nhds
      · rw [eventually_nhdsWithin_iff]
        refine Eventually.of_forall fun p ⟨hp_omega, hp_U⟩ n ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (infCoeffA_pos _ n).le]
        exact (mul_le_of_le_one_right (infCoeffA_pos _ n).le
          (pow_le_one₀ (norm_nonneg _) (hp_norm hp_omega))).trans (hM_bound p.1 hp_U.1 n)
    have hval₀ : infH (invBinaryCoord b₀) 1 =
        ∑' n : ℕ, (infCoeffA (invBinaryCoord b₀) n : ℂ) * (1 : ℂ) ^ n :=
      infH_eq_tsum_of_mem_admInfSet_of_mem_closedUnitDisc
        ((binaryCoord_lt_one_half_iff _).mp
          ((binaryCoord_invBinaryCoord ⟨hb₀.1, hb₀.2.le.trans (by norm_num)⟩).symm ▸ hb₀.2))
        (mem_closedUnitDisc_iff.mpr (by simp))
    have hcongr : (fun p : ℝ × ℂ ↦ ∑' n : ℕ, (infCoeffA (invBinaryCoord p.1) n : ℂ) * p.2 ^ n)
        =ᶠ[𝓝[omegaParamSet ∩ (u ×ˢ Set.univ)] (b₀, (1 : ℂ))]
          fun p : ℝ × ℂ ↦ infH (invBinaryCoord p.1) p.2 := by
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      refine Eventually.of_forall fun p ⟨hp_omega, hp_U⟩ ↦ ?_
      have hb_oo := hu_sub hp_U.1
      have hk_adm := (binaryCoord_lt_one_half_iff _).mp
        ((binaryCoord_invBinaryCoord ⟨hb_oo.1, hb_oo.2.le.trans (by norm_num)⟩).symm ▸ hb_oo.2)
      exact (infH_eq_tsum_of_mem_admInfSet_of_mem_closedUnitDisc hk_adm
        (mem_closedUnitDisc_iff.mpr (hp_norm hp_omega))).symm
    have hlim' : Tendsto (fun p : ℝ × ℂ ↦ infH (invBinaryCoord p.1) p.2)
        (𝓝[omegaParamSet ∩ (u ×ˢ Set.univ)] (b₀, (1 : ℂ))) (𝓝 (infH (invBinaryCoord b₀) 1)) := by
      rw [hval₀]; exact hlim.congr' hcongr
    dsimp only [ContinuousWithinAt]
    rwa [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hU_mem)] at hlim'

end OmegaContinuity
end Papers.arxiv_2609_03653
end
