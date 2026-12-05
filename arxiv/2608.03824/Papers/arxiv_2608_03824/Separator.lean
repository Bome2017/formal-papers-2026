module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longcheng Li, Qian Li, Xingjian Li, Qipeng
   Liu, "Impossibility of Perfectly Complete Many-Round Key Agreement in the QROM",
   arXiv:2608.03824, https://arxiv.org/abs/2608.03824. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Data.Finset.Piecewise
import Papers.arxiv_2608_03824.BooleanAnalysis
import Papers.arxiv_2608_03824.DiscreteMarkov

/-!
# Decision Tree Separator for Disjoint Polynomial Supports (`lem:separator`)

Formalizes Lemma 3.5 (`lem:separator`) of "Impossibility of Perfectly Complete Many-Round Key
Agreement in the QROM" (`arXiv:2608.03824`): given two real-valued functions `p, q` of degree at
most `d` on the Boolean cube `{0, 1}^N` whose product vanishes everywhere, there exists a
deterministic decision tree (`Cslib.DecisionTree`) of depth at most `16 * d ^ 4` that, under the
promise `p z + q z ≠ 0`, determines whether `p z ≠ 0` (`true`) or `q z ≠ 0` (`false`).

## Main results

* `Papers.arxiv_2608_03824.exists_disjoint_support_separator`: Lemma 3.5 (`lem:separator`),
  constructing the deterministic decision tree separator of depth at most `16 * d ^ 4`.
-/

public section

namespace Papers.arxiv_2608_03824

open Finset Cslib Cslib.BitString Cslib.DecisionTree

/-! ### Simultaneous disjoint block flips -/

/-- Flip in `z` all coordinates belonging to blocks `E i` for which `y i = true`. -/
private def flipDisjointBlocks {ι : Type*} {b : ℕ} [DecidableEq ι]
    (E : Fin b → Finset ι) (z : ι → Bool) (y : Fin b → Bool) : ι → Bool :=
  fun u ↦ if ∃ i : Fin b, y i = true ∧ u ∈ E i then !z u else z u

/-- For pairwise disjoint blocks `E`, each output coordinate of `flipDisjointBlocks E z y` has
degree at most `1` as a function of `y`. -/
private theorem bitVal_flipDisjointBlocks_mem_lowDegree {ι : Type*} {b : ℕ} [DecidableEq ι]
    {E : Fin b → Finset ι} (hE : Pairwise fun i j ↦ Disjoint (E i) (E j))
    (z : ι → Bool) (u : ι) :
    (fun y ↦ bitVal ℝ (flipDisjointBlocks E z y u)) ∈ lowDegree ℝ (Fin b) 1 := by
  by_cases hu : ∃ i : Fin b, u ∈ E i
  · obtain ⟨i, hi⟩ := hu
    have hiff (y : Fin b → Bool) : (∃ j : Fin b, y j = true ∧ u ∈ E j) ↔ y i = true := by
      constructor
      · rintro ⟨j, hjy, hju⟩
        have hji : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hE hne) hju hi
        exact hji ▸ hjy
      · intro hyi
        exact ⟨i, hyi, hi⟩
    have hfun : (fun y ↦ bitVal ℝ (flipDisjointBlocks E z y u)) =
        fun y ↦ bitVal ℝ (if y i = true then !z u else z u) := by
      funext y
      simp only [flipDisjointBlocks, hiff]
    rw [hfun]
    cases hzu : z u
    · convert bitVal_mem_lowDegree (R := ℝ) i using 1
      funext y
      cases hyi : y i <;> simp
    · convert one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) i) using 1
      funext y
      cases hyi : y i <;> simp [bitVal, hyi]
  · push Not at hu
    have hfun : (fun y ↦ bitVal ℝ (flipDisjointBlocks E z y u)) = fun _ ↦ bitVal ℝ (z u) := by
      funext y
      have hno : ¬ ∃ i : Fin b, y i = true ∧ u ∈ E i := fun ⟨i, _, hiu⟩ ↦ hu i hiu
      simp [flipDisjointBlocks, hno]
    rw [hfun]
    exact const_mem_lowDegree 1 _

/-! ### Single-stage hitting set via the discrete Markov inequality -/

/-- One stage of the separator construction under the symmetry-broken assumption `0 < s zStar`,
where `s = p ^ 2 - q ^ 2` attains its maximum absolute value at `zStar`. -/
private theorem exists_hitting_set_of_pos_max {ι : Type*} [Finite ι] [DecidableEq ι]
    {p q : (ι → Bool) → ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hdisj : ∀ z, p z * q z = 0)
    {zStar : ι → Bool}
    (hmax : ∀ z, |p z ^ 2 - q z ^ 2| ≤ |p zStar ^ 2 - q zStar ^ 2|)
    (hpos : 0 < p zStar ^ 2 - q zStar ^ 2) :
    ∃ S : Finset ι,
      #S ≤ 8 * (max (totalDegree p) (totalDegree q)) ^ 3 ∧
      ∀ a : ι → Bool,
        totalDegree (fun x ↦ p (S.piecewise a x)) + totalDegree (fun x ↦ q (S.piecewise a x)) <
          totalDegree p + totalDegree q := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let D : ℕ := max (totalDegree p) (totalDegree q)
  let s : (ι → Bool) → ℝ := fun z ↦ p z ^ 2 - q z ^ 2
  have hs_deg : s ∈ lowDegree ℝ ι (2 * D) := by
    have hpD : p ∈ lowDegree ℝ ι D :=
      lowDegree_mono (le_max_left _ _) (mem_lowDegree_totalDegree p)
    have hqD : q ∈ lowDegree ℝ ι D :=
      lowDegree_mono (le_max_right _ _) (mem_lowDegree_totalDegree q)
    exact Submodule.sub_mem _ (pow_mem_lowDegree hpD 2) (pow_mem_lowDegree hqD 2)
  have hqzStar : q zStar = 0 := by
    rcases mul_eq_zero.mp (hdisj zStar) with hp0 | hq0
    · exfalso
      rw [hp0, zero_pow two_ne_zero, zero_sub] at hpos
      nlinarith [sq_nonneg (q zStar)]
    · exact hq0
  have hdeg_q_pos : 0 < totalDegree q := (totalDegree_pos_of_mul_eq_zero hp hq hdisj).2
  obtain ⟨F, hFprop, hFdisj, _, hFhit⟩ :=
    exists_maximal_disjoint_max_fourier_supports (Nat.ne_of_gt hdeg_q_pos)
  let b : ℕ := #F
  let M : Fin b → Finset ι := fun i ↦ (F.equivFin.symm i).val
  have hMF (i : Fin b) : M i ∈ F := (F.equivFin.symm i).property
  have hMinj : Function.Injective M := fun i j hij ↦
    F.equivFin.symm.injective (Subtype.ext hij)
  have hMdisj : Pairwise fun i j ↦ Disjoint (M i) (M j) := fun i j hij ↦
    hFdisj (hMF i) (hMF j) (hMinj.ne hij)
  have hE_ex : ∀ i : Fin b,
      ∃ E : Finset ι, E ⊆ M i ∧ E.Nonempty ∧
        q (fun u ↦ if u ∈ E then !zStar u else zStar u) ≠ 0 :=
    fun i ↦ exists_nonempty_flip_subset_ne_zero (hFprop (M i) (hMF i)).1
      (hFprop (M i) (hMF i)).2 hqzStar
  let E : Fin b → Finset ι := fun i ↦ (hE_ex i).choose
  have hE_sub (i : Fin b) : E i ⊆ M i := (hE_ex i).choose_spec.1
  have hE_ne (i : Fin b) : q (fun u ↦ if u ∈ E i then !zStar u else zStar u) ≠ 0 :=
    (hE_ex i).choose_spec.2.2
  have hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j) := fun i j hij ↦
    (hMdisj hij).mono (hE_sub i) (hE_sub j)
  -- Restrict `s` to simultaneous block flips and normalize by `|s zStar|`
  let r : (Fin b → Bool) → ℝ := fun y ↦ s (flipDisjointBlocks E zStar y) / |s zStar|
  have hr_deg : totalDegree r ≤ 2 * D := by
    have hcomp : (fun y ↦ s (flipDisjointBlocks E zStar y)) ∈ lowDegree ℝ (Fin b) (2 * D) :=
      comp_mem_lowDegree (bitVal_flipDisjointBlocks_mem_lowDegree hE_disj zStar) hs_deg
    have hr_smul : r = (|s zStar|)⁻¹ • fun y ↦ s (flipDisjointBlocks E zStar y) := by
      funext y
      simp only [r, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hr_smul]
    exact totalDegree_le_of_mem_lowDegree (Submodule.smul_mem _ _ hcomp)
  have hsStar_abs : |s zStar| = s zStar := abs_of_pos hpos
  have hr_bound (y : Fin b → Bool) : |r y| ≤ 1 := by
    simp only [r, abs_div, abs_abs]
    rw [div_le_one (abs_pos.mpr hpos.ne')]
    exact hmax (flipDisjointBlocks E zStar y)
  have hr_zero : r (fun _ ↦ false) = 1 := by
    have hfl : flipDisjointBlocks E zStar (fun _ ↦ false) = zStar := by
      funext u
      simp [flipDisjointBlocks]
    simp only [r, hfl, hsStar_abs]
    exact div_self hpos.ne'
  have hr_sign (y : Fin b → Bool) (hy : weight y = 1) : r y * r (fun _ ↦ false) ≤ 0 := by
    rw [hr_zero, mul_one]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hy
    have hfl : flipDisjointBlocks E zStar y = fun u ↦ if u ∈ E i then !zStar u else zStar u := by
      funext u
      have hiff : (∃ j : Fin b, y j = true ∧ u ∈ E j) ↔ u ∈ E i := by
        constructor
        · rintro ⟨j, hjy, hju⟩
          have hjmem : j ∈ ({j : Fin b | y j = true} : Finset (Fin b)) := by simp [hjy]
          rw [hi, Finset.mem_singleton] at hjmem
          exact hjmem ▸ hju
        · intro hiu
          have himem : i ∈ ({j : Fin b | y j = true} : Finset (Fin b)) := by
            rw [hi]
            exact Finset.mem_singleton_self i
          exact ⟨i, (Finset.mem_filter.mp himem).2, hiu⟩
      simp only [flipDisjointBlocks, hiff]
    have hq_ne : q (flipDisjointBlocks E zStar y) ≠ 0 := hfl ▸ hE_ne i
    have hp_eq : p (flipDisjointBlocks E zStar y) = 0 :=
      (mul_eq_zero.mp (hdisj (flipDisjointBlocks E zStar y))).resolve_right hq_ne
    have hs_neg : s (flipDisjointBlocks E zStar y) ≤ 0 := by
      simp only [s, hp_eq, zero_pow two_ne_zero, zero_sub]
      nlinarith [sq_nonneg (q (flipDisjointBlocks E zStar y))]
    exact div_nonpos_of_nonpos_of_nonneg hs_neg (abs_nonneg _)
  have hb_le : b ≤ 8 * D ^ 2 := by
    have hdm := discrete_markov_sq_bound hr_bound (by rw [hr_zero, abs_one]) hr_sign
    have hsq : totalDegree r ^ 2 ≤ (2 * D) ^ 2 := Nat.pow_le_pow_left hr_deg 2
    nlinarith
  -- Collect `S = ⋃_{M ∈ F} M`
  let S : Finset ι := F.biUnion id
  have hScard : #S ≤ 8 * D ^ 3 := by
    have h1 : #S ≤ ∑ T ∈ F, #T := Finset.card_biUnion_le
    have h2 : ∑ T ∈ F, #T = b * totalDegree q := by
      calc
        ∑ T ∈ F, #T = ∑ _T ∈ F, totalDegree q :=
          Finset.sum_congr rfl fun T hT ↦ (hFprop T hT).1
        _ = b * totalDegree q := by simp [b]
    have hqD : totalDegree q ≤ D := le_max_right _ _
    calc
      #S ≤ b * totalDegree q := h2 ▸ h1
      _ ≤ (8 * D ^ 2) * D := Nat.mul_le_mul hb_le hqD
      _ = 8 * D ^ 3 := by ring
  have hShit : ∀ T : Finset ι, #T = totalDegree q → fourierCoeff q T ≠ 0 → ¬ Disjoint T S := by
    intro T hTcard hTcoeff hTdisj
    obtain ⟨M₀, hM₀F, hTM₀⟩ := hFhit T hTcard hTcoeff
    exact hTM₀ (hTdisj.mono_right (Finset.subset_biUnion_of_mem id hM₀F))
  refine ⟨S, hScard, fun a ↦ ?_⟩
  have hp_le := totalDegree_comp_piecewise_le S a p
  have hq_lt := totalDegree_comp_piecewise_lt (Nat.ne_of_gt hdeg_q_pos) hShit a
  omega

/-- Symmetric single-stage hitting set: given nonzero `p, q` with disjoint supports, there exists
a variable set `S` of size at most `8 * (max (deg p) (deg q)) ^ 3` such that every assignment to
`S` strictly reduces `deg p + deg q`. -/
private theorem exists_hitting_set_of_disjoint_supports {ι : Type*} [Finite ι] [DecidableEq ι]
    {p q : (ι → Bool) → ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hdisj : ∀ z, p z * q z = 0) :
    ∃ S : Finset ι,
      #S ≤ 8 * (max (totalDegree p) (totalDegree q)) ^ 3 ∧
      ∀ a : ι → Bool,
        totalDegree (fun x ↦ p (S.piecewise a x)) + totalDegree (fun x ↦ q (S.piecewise a x)) <
          totalDegree p + totalDegree q := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let s : (ι → Bool) → ℝ := fun z ↦ p z ^ 2 - q z ^ 2
  obtain ⟨zStar, -, hzStar_max⟩ :=
    Finset.exists_max_image Finset.univ (fun z ↦ |s z|) Finset.univ_nonempty
  have hsStar_ne : s zStar ≠ 0 := by
    obtain ⟨z₀, hz₀⟩ := boolSupport_nonempty_of_ne_zero hp
    rw [mem_boolSupport] at hz₀
    have hqz₀ : q z₀ = 0 := (mul_eq_zero.mp (hdisj z₀)).resolve_left hz₀
    have hsz₀ : 0 < |s z₀| := by
      simp only [s, hqz₀, zero_pow two_ne_zero, sub_zero, abs_pow]
      positivity
    have hle : |s z₀| ≤ |s zStar| := hzStar_max z₀ (Finset.mem_univ z₀)
    exact abs_pos.mp (hsz₀.trans_le hle)
  rcases lt_or_gt_of_ne hsStar_ne with hneg | hpos
  · -- Symmetric case: `s zStar < 0`, swap `p` and `q`
    have hdisj' : ∀ z, q z * p z = 0 := fun z ↦ by rw [mul_comm]; exact hdisj z
    have hmax' : ∀ z, |q z ^ 2 - p z ^ 2| ≤ |q zStar ^ 2 - p zStar ^ 2| := by
      intro z
      simpa only [s, abs_sub_comm] using hzStar_max z (Finset.mem_univ z)
    have hpos' : 0 < q zStar ^ 2 - p zStar ^ 2 := by
      simp only [s] at hneg
      linarith
    obtain ⟨S, hScard, hSdrop⟩ := exists_hitting_set_of_pos_max hq hp hdisj' hmax' hpos'
    refine ⟨S, ?_, fun a ↦ ?_⟩
    · simpa [max_comm] using hScard
    · have := hSdrop a
      omega
  · exact exists_hitting_set_of_pos_max hp hq hdisj
      (fun z ↦ hzStar_max z (Finset.mem_univ z)) hpos

/-! ### Recursive decision tree construction (`lem:separator`) -/

private theorem exists_separator_aux {ι : Type*} [Finite ι] (d : ℕ) :
    ∀ m : ℕ, ∀ (p q : (ι → Bool) → ℝ),
      totalDegree p ≤ d → totalDegree q ≤ d →
      totalDegree p + totalDegree q ≤ m →
      (∀ z, p z * q z = 0) →
      ∃ T : DecisionTree ι Bool,
        T.depth ≤ m * (8 * d ^ 3) ∧
        ∀ z, p z + q z ≠ 0 → (T.eval z = true ↔ p z ≠ 0) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro m
  induction m with
  | zero =>
    intro p q _ _ hm hdisj
    by_cases hp : p = 0
    · refine ⟨.leaf false, by simp, fun z _ ↦ ?_⟩
      simp [hp]
    · by_cases hq : q = 0
      · refine ⟨.leaf true, by simp, fun z hsum ↦ ?_⟩
        simpa [hq] using hsum
      · exfalso
        have hpos := totalDegree_pos_of_mul_eq_zero hp hq hdisj
        omega
  | succ m ih =>
    intro p q hdp hdq hm hdisj
    by_cases hp : p = 0
    · refine ⟨.leaf false, Nat.zero_le _, fun z _ ↦ ?_⟩
      simp [hp]
    · by_cases hq : q = 0
      · refine ⟨.leaf true, Nat.zero_le _, fun z hsum ↦ ?_⟩
        simpa [hq] using hsum
      · obtain ⟨S, hScard, hSdrop⟩ := exists_hitting_set_of_disjoint_supports hp hq hdisj
        have hDle : max (totalDegree p) (totalDegree q) ≤ d := max_le hdp hdq
        have hSbound : #S ≤ 8 * d ^ 3 :=
          hScard.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hDle 3))
        have hsub_ex : ∀ a : ι → Bool,
            ∃ T : DecisionTree ι Bool,
              T.depth ≤ m * (8 * d ^ 3) ∧
              ∀ z, p (S.piecewise a z) + q (S.piecewise a z) ≠ 0 →
                (T.eval z = true ↔ p (S.piecewise a z) ≠ 0) := by
          intro a
          exact ih (fun x ↦ p (S.piecewise a x)) (fun x ↦ q (S.piecewise a x))
            ((totalDegree_comp_piecewise_le S a p).trans hdp)
            ((totalDegree_comp_piecewise_le S a q).trans hdq)
            (Nat.lt_succ_iff.mp ((hSdrop a).trans_le hm))
            (fun z ↦ hdisj (S.piecewise a z))
        let sub (a : ι → Bool) : DecisionTree ι Bool := (hsub_ex a).choose
        let T : DecisionTree ι Bool := graft S.toList sub (fun _ ↦ false)
        refine ⟨T, ?_, ?_⟩
        · have hd := depth_graft_le S.toList sub (fun _ ↦ false)
            (fun a ↦ (hsub_ex a).choose_spec.1)
          rw [Finset.length_toList] at hd
          calc
            T.depth ≤ #S + m * (8 * d ^ 3) := hd
            _ ≤ 8 * d ^ 3 + m * (8 * d ^ 3) := Nat.add_le_add_right hSbound _
            _ = (m + 1) * (8 * d ^ 3) := by ring
        · intro z hsum
          rw [eval_graft]
          let az : ι → Bool := fun j ↦ if j ∈ S.toList then z j else false
          have hpiece : S.piecewise az z = z := by
            funext j
            by_cases hj : j ∈ S
            · simp [Finset.piecewise, hj, az]
            · simp [Finset.piecewise, hj]
          have hspec := (hsub_ex az).choose_spec.2 z
          simpa only [hpiece] using hspec (hpiece.symm ▸ hsum)

/-- **Lemma 3.5 (`lem:separator`, Disjoint-support separator)**: given two functions
`p, q : (ι → Bool) → ℝ` of polynomial degree at most `d` such that `p z * q z = 0` for all `z`,
there exists a deterministic decision tree `T` of depth at most `16 * d ^ 4` such that, whenever
`p z + q z ≠ 0`, `T.eval z = true ↔ p z ≠ 0` and `T.eval z = false ↔ q z ≠ 0`. -/
theorem exists_disjoint_support_separator {ι : Type*} [Finite ι]
    {d : ℕ} {p q : (ι → Bool) → ℝ}
    (hdp : totalDegree p ≤ d) (hdq : totalDegree q ≤ d)
    (hdisj : ∀ z, p z * q z = 0) :
    ∃ T : DecisionTree ι Bool,
      T.depth ≤ 16 * d ^ 4 ∧
      ∀ z, p z + q z ≠ 0 →
        (T.eval z = true ↔ p z ≠ 0) ∧ (T.eval z = false ↔ q z ≠ 0) := by
  obtain ⟨T, hdepth, heval⟩ := exists_separator_aux d (2 * d) p q hdp hdq (by omega) hdisj
  refine ⟨T, ?_, fun z hsum ↦ ?_⟩
  · calc
      T.depth ≤ (2 * d) * (8 * d ^ 3) := hdepth
      _ = 16 * d ^ 4 := by ring
  · have ht := heval z hsum
    refine ⟨ht, ?_⟩
    constructor
    · intro hfalse hq0
      have hp0 : p z ≠ 0 := by
        intro hp0
        rw [hp0, hq0, add_zero] at hsum
        exact hsum rfl
      have htrue := ht.mpr hp0
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue
    · intro hqne
      have hp0 : p z = 0 := (mul_eq_zero.mp (hdisj z)).resolve_right hqne
      cases hTv : T.eval z with
      | false => rfl
      | true => exact absurd hp0 (ht.mp hTv)

end Papers.arxiv_2608_03824

end
