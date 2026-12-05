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

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.MaximalSupport
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Fintype.Pi

/-!
# Boolean Function Analysis Primitives for `arxiv-2608.03824`

Boolean-function analysis lemmas supporting the formalization of
"Impossibility of Perfectly Complete Many-Round Key Agreement in the QROM"
(`arXiv:2608.03824`), built directly on `CslibFrontier`'s Boolean analysis carriers
(`Cslib.BitString.lowDegree`, `Cslib.BitString.totalDegree`, `Cslib.BitString.fourierCoeff`).

## Main definitions

* `Papers.arxiv_2608_03824.boolSupport`: the finite support `{x | f x ≠ 0}` of a real-valued
  function on the Boolean cube.

## Main results

* `Papers.arxiv_2608_03824.card_boolSupport_ge_two_pow_sub_degree`: Lemma 2.1 (`lem:support`,
  Nisan–Szegedy), proving `|\mathrm{supp}(f)| ≥ 2^{N - d}` for every nonzero real function of
  degree at most `d` on `{0, 1}^N`.
* `Papers.arxiv_2608_03824.exists_maximal_disjoint_max_fourier_supports`: existence of a
  maximal pairwise-disjoint family of maximum-degree Fourier supports.
* `Papers.arxiv_2608_03824.totalDegree_comp_piecewise_lt`: fixing all variables in a hitting set
  for the maximum-degree supports strictly decreases the polynomial degree.
* `Papers.arxiv_2608_03824.exists_nonempty_flip_subset_ne_zero`: any maximum-degree support
  contains a nonempty flip block witnessing a nonzero value away from a zero `z`.
-/

public section

namespace Papers.arxiv_2608_03824

open Finset Cslib.BitString

/-! ### Support of real functions on the Boolean cube -/

/-- The finite support `{x | f x ≠ 0}` of a real-valued function on the Boolean cube `ι → Bool`. -/
noncomputable def boolSupport {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) : Finset (ι → Bool) := by
  classical
  exact Finset.univ.filter fun x ↦ f x ≠ 0

/-- Membership characterization of `boolSupport`. -/
@[simp]
theorem mem_boolSupport {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ} {x : ι → Bool} :
    x ∈ boolSupport f ↔ f x ≠ 0 := by
  classical
  simp [boolSupport]

/-- The support of a nonzero function is nonempty. -/
theorem boolSupport_nonempty_of_ne_zero {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ}
    (hf : f ≠ 0) : (boolSupport f).Nonempty := by
  classical
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hf
  funext x
  have hx : x ∉ boolSupport f := h ▸ Finset.notMem_empty x
  rw [mem_boolSupport, not_not] at hx
  exact hx

/-- Two functions with everywhere-zero product have disjoint supports. -/
theorem disjoint_boolSupport_of_mul_eq_zero {ι : Type*} [Fintype ι] {f g : (ι → Bool) → ℝ}
    (h : ∀ z, f z * g z = 0) : Disjoint (boolSupport f) (boolSupport g) := by
  rw [Finset.disjoint_left]
  intro z hzf hzg
  rw [mem_boolSupport] at hzf hzg
  exact mul_ne_zero hzf hzg (h z)

/-! ### Support size lower bound (`lem:support`) -/

/-- **Lemma 2.1 (`lem:support`, Nisan–Szegedy 1994)**: every nonzero real-valued function `f` on
`ι → Bool` of degree at most `d` has support of size at least `2 ^ (|ι| - d)`. -/
theorem card_boolSupport_ge_two_pow_sub_degree {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ}
    {d : ℕ} (hf : f ≠ 0) (hdeg : totalDegree f ≤ d) :
    2 ^ (Fintype.card ι - d) ≤ (boolSupport f).card := by
  classical
  by_cases hd0 : totalDegree f = 0
  · have hzero : ∀ T : Finset ι, ∅ ⊂ T → fourierCoeff f T = 0 := by
      intro T hT
      have hpos : 0 < #T := Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hT.ne')
      exact fourierCoeff_eq_zero_of_mem_lowDegree
        (hd0 ▸ mem_lowDegree_totalDegree f) hpos
    have hconst : ∀ x : ι → Bool, f x = fourierCoeff f ∅ :=
      apply_eq_fourierCoeff_empty_of_maximal hzero
    have hc0 : fourierCoeff f ∅ ≠ 0 := by
      intro h0
      apply hf
      funext x
      rw [hconst x, h0, Pi.zero_apply]
    have hsupp : boolSupport f = Finset.univ := by
      ext x
      simp only [mem_boolSupport, Finset.mem_univ, iff_true, hconst x]
      exact hc0
    rw [hsupp, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  · obtain ⟨S, hScard, hScoeff⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero hd0
    have hmax : ∀ T : Finset ι, S ⊂ T → fourierCoeff f T = 0 := by
      intro T hST
      have hlt : totalDegree f < #T := hScard ▸ Finset.card_lt_card hST
      exact fourierCoeff_eq_zero_of_mem_lowDegree (mem_lowDegree_totalDegree f) hlt
    let extAssign (a : {i : ι // i ∉ S} → Bool) : ι → Bool :=
      fun i ↦ if hi : i ∈ S then false else a ⟨i, hi⟩
    have hex : ∀ a : {i : ι // i ∉ S} → Bool,
        ∃ y : ι → Bool, (∀ i, i ∉ S → y i = extAssign a i) ∧ f y ≠ 0 :=
      fun a ↦ exists_ne_zero_on_face_of_fourierCoeff_maximal S f hScoeff hmax (extAssign a)
    let wit (a : {i : ι // i ∉ S} → Bool) : ι → Bool := (hex a).choose
    have hwit_agree (a : {i : ι // i ∉ S} → Bool) (i : ι) (hi : i ∉ S) :
        wit a i = a ⟨i, hi⟩ := by
      have h1 := (hex a).choose_spec.1 i hi
      simpa [extAssign, hi] using h1
    have hwit_mem (a : {i : ι // i ∉ S} → Bool) : wit a ∈ boolSupport f := by
      rw [mem_boolSupport]
      exact (hex a).choose_spec.2
    have hwit_inj : Function.Injective wit := by
      intro a b hab
      funext ⟨i, hi⟩
      rw [← hwit_agree a i hi, ← hwit_agree b i hi, hab]
    have hcard_le : Fintype.card ({i : ι // i ∉ S} → Bool) ≤ (boolSupport f).card := by
      have hsub : Finset.univ.image wit ⊆ boolSupport f := by
        intro y hy
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
        exact hwit_mem a
      calc
        Fintype.card ({i : ι // i ∉ S} → Bool) = (Finset.univ.image wit).card := by
          rw [Finset.card_image_of_injective _ hwit_inj, Finset.card_univ]
        _ ≤ (boolSupport f).card := Finset.card_le_card hsub
    have hcard_compl : Fintype.card {i : ι // i ∉ S} = Fintype.card ι - #S := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [Fintype.card_fun, Fintype.card_bool, hcard_compl, hScard] at hcard_le
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hdeg _)).trans hcard_le

/-! ### Degree positivity, maximal disjoint supports, and restriction degree drop -/

/-- If two nonzero real functions on the Boolean cube have disjoint supports, then both have
strictly positive polynomial degree. -/
theorem totalDegree_pos_of_mul_eq_zero {ι : Type*} [Finite ι] {p q : (ι → Bool) → ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hdisj : ∀ z, p z * q z = 0) :
    0 < totalDegree p ∧ 0 < totalDegree q := by
  classical
  have := Fintype.ofFinite ι
  have aux : ∀ {f g : (ι → Bool) → ℝ}, f ≠ 0 → g ≠ 0 → (∀ z, f z * g z = 0) →
      0 < totalDegree f := by
    intro f g hf hg hfg
    by_contra h0
    have hd0 : totalDegree f = 0 := Nat.eq_zero_of_not_pos h0
    have hzero : ∀ T : Finset ι, ∅ ⊂ T → fourierCoeff f T = 0 := fun T hT ↦
      fourierCoeff_eq_zero_of_mem_lowDegree (hd0 ▸ mem_lowDegree_totalDegree f)
        (Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hT.ne'))
    have hconst : ∀ x, f x = fourierCoeff f ∅ :=
      apply_eq_fourierCoeff_empty_of_maximal hzero
    have hc : fourierCoeff f ∅ ≠ 0 := fun h ↦
      hf (funext fun x ↦ by rw [hconst x, h, Pi.zero_apply])
    apply hg
    funext z
    have hmul := hfg z
    rw [hconst z] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hc
  exact ⟨aux hp hq hdisj, aux hq hp fun z ↦ by rw [mul_comm]; exact hdisj z⟩

/-- Every real function of positive degree on the Boolean cube admits a nonempty maximal
pairwise-disjoint family of maximum-degree Fourier supports. -/
theorem exists_maximal_disjoint_max_fourier_supports {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : (ι → Bool) → ℝ} (hq : totalDegree q ≠ 0) :
    ∃ F : Finset (Finset ι),
      (∀ M ∈ F, #M = totalDegree q ∧ fourierCoeff q M ≠ 0) ∧
      (F : Set (Finset ι)).PairwiseDisjoint id ∧
      F.Nonempty ∧
      ∀ T : Finset ι, #T = totalDegree q → fourierCoeff q T ≠ 0 →
        ∃ M ∈ F, ¬ Disjoint T M := by
  classical
  let good (F : Finset (Finset ι)) : Prop :=
    (∀ M ∈ F, #M = totalDegree q ∧ fourierCoeff q M ≠ 0) ∧
      (F : Set (Finset ι)).PairwiseDisjoint id
  let fam : Finset (Finset (Finset ι)) := Finset.univ.filter good
  have hne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [good]⟩⟩
  obtain ⟨F, hFmem, hFmax⟩ := Finset.exists_max_image fam Finset.card hne
  have hFgood : good F := (Finset.mem_filter.mp hFmem).2
  have hhit : ∀ T : Finset ι, #T = totalDegree q → fourierCoeff q T ≠ 0 →
      ∃ M ∈ F, ¬ Disjoint T M := by
    intro T hTcard hTcoeff
    by_contra hall
    push Not at hall
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hTnotmem : T ∉ F := by
      intro hmem
      have hdisj := hall T hmem
      rw [disjoint_self] at hdisj
      exact hTne.ne_empty hdisj
    have hgoodIns : good (insert T F) := by
      refine ⟨?_, ?_⟩
      · intro M hM
        rcases Finset.mem_insert.mp hM with rfl | hMF
        · exact ⟨hTcard, hTcoeff⟩
        · exact hFgood.1 M hMF
      · intro A hA B hB hAB
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hA hB
        rcases hA with rfl | hAF <;> rcases hB with rfl | hBF
        · exact (hAB rfl).elim
        · exact hall B hBF
        · exact (hall A hAF).symm
        · exact hFgood.2 hAF hBF hAB
    have hinsMem : insert T F ∈ fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgoodIns⟩
    have hle := hFmax (insert T F) hinsMem
    rw [Finset.card_insert_of_notMem hTnotmem] at hle
    omega
  obtain ⟨T₀, hT₀card, hT₀coeff⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero hq
  obtain ⟨M₀, hM₀, _⟩ := hhit T₀ hT₀card hT₀coeff
  exact ⟨F, hFgood.1, hFgood.2, ⟨M₀, hM₀⟩, hhit⟩

/-- Fixing the coordinates in `S` to `a` cannot increase the degree of a function on the Boolean
cube. -/
theorem totalDegree_comp_piecewise_le {ι : Type*} [Finite ι] [DecidableEq ι]
    (S : Finset ι) (a : ι → Bool) (f : (ι → Bool) → ℝ) :
    totalDegree (fun x ↦ f (S.piecewise a x)) ≤ totalDegree f := by
  refine totalDegree_le_of_mem_lowDegree ?_
  refine comp_mem_lowDegree (φ := fun x ↦ S.piecewise a x) (fun i ↦ ?_)
    (mem_lowDegree_totalDegree f)
  by_cases hi : i ∈ S
  · simpa [Finset.piecewise, hi] using const_mem_lowDegree (R := ℝ) (ι := ι) 1 (bitVal ℝ (a i))
  · simpa [Finset.piecewise, hi] using bitVal_mem_lowDegree (R := ℝ) i

/-- Evaluating a Walsh character `chi ℝ T` on a piecewise assignment `S.piecewise a x` factors into
the fixed part on `T ∩ S` and the free character on `T \ S`. -/
private theorem chi_piecewise {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (a x : ι → Bool) :
    chi ℝ T (S.piecewise a x) = chi ℝ (T ∩ S) a * chi ℝ (T \ S) x := by
  have h1 : Disjoint (T ∩ S) (T \ S) :=
    Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
  have h2 : (T ∩ S) ∪ (T \ S) = T := by
    rw [Finset.union_comm]
    exact Finset.sdiff_union_inter T S
  rw [chi_eq_prod_signVal, chi_eq_prod_signVal, chi_eq_prod_signVal]
  conv_lhs => rw [← h2]
  rw [Finset.prod_union h1]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Finset.piecewise, (Finset.mem_inter.mp hi).2]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Finset.piecewise, (Finset.mem_sdiff.mp hi).2]

/-- If `S` intersects every maximum-degree Fourier support of a nonconstant function `q`, then
fixing all coordinates in `S` strictly decreases the degree of `q`. -/
theorem totalDegree_comp_piecewise_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : (ι → Bool) → ℝ} (hq : totalDegree q ≠ 0) {S : Finset ι}
    (hS : ∀ T : Finset ι, #T = totalDegree q → fourierCoeff q T ≠ 0 → ¬ Disjoint T S)
    (a : ι → Bool) :
    totalDegree (fun x ↦ q (S.piecewise a x)) < totalDegree q := by
  have hmem : (fun x ↦ q (S.piecewise a x)) ∈ lowDegree ℝ ι (totalDegree q - 1) := by
    have hexp : (fun x ↦ q (S.piecewise a x)) =
        ∑ T : Finset ι, (fourierCoeff q T * chi ℝ (T ∩ S) a) • chi ℝ (T \ S) := by
      funext x
      rw [← sum_fourierCoeff_mul_chi q (S.piecewise a x)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [chi_piecewise, mul_assoc]
    rw [hexp]
    refine Submodule.sum_mem _ fun T _ ↦ ?_
    by_cases hT0 : fourierCoeff q T = 0
    · simp [hT0]
    · refine Submodule.smul_mem _ _ ?_
      have hTle : #T ≤ totalDegree q := card_le_totalDegree_of_fourierCoeff_ne_zero hT0
      have hcard : #(T \ S) ≤ totalDegree q - 1 := by
        rcases eq_or_lt_of_le hTle with hTeq | hTlt
        · have hnd := hS T hTeq hT0
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨i, hiT, hiS⟩ := hnd
          have hss : T \ S ⊂ T :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset, fun h ↦ (Finset.mem_sdiff.mp (h ▸ hiT)).2 hiS⟩
          have hlt : #(T \ S) < #T := Finset.card_lt_card hss
          omega
        · have hle : #(T \ S) ≤ #T := Finset.card_le_card Finset.sdiff_subset
          omega
      exact lowDegree_mono hcard (chi_mem_lowDegree (T \ S))
  have hle := totalDegree_le_of_mem_lowDegree hmem
  omega

/-- If `M` is a maximum-degree Fourier support of `q` and `q z = 0`, then there exists a nonempty
subset `E ⊆ M` such that flipping the coordinates of `z` in `E` makes `q` nonzero. -/
theorem exists_nonempty_flip_subset_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : (ι → Bool) → ℝ} {M : Finset ι} (hMcard : #M = totalDegree q)
    (hMcoeff : fourierCoeff q M ≠ 0) {z : ι → Bool} (hz : q z = 0) :
    ∃ E : Finset ι, E ⊆ M ∧ E.Nonempty ∧
      q (fun i ↦ if i ∈ E then !z i else z i) ≠ 0 := by
  have hmax : ∀ T : Finset ι, M ⊂ T → fourierCoeff q T = 0 := fun T hMT ↦
    fourierCoeff_eq_zero_of_mem_lowDegree (mem_lowDegree_totalDegree q)
      (hMcard ▸ Finset.card_lt_card hMT)
  obtain ⟨y, hy_agree, hqy⟩ :=
    exists_ne_zero_on_face_of_fourierCoeff_maximal M q hMcoeff hmax z
  let E : Finset ι := Finset.univ.filter fun i ↦ y i ≠ z i
  have hEM : E ⊆ M := by
    intro i hi
    by_contra hiM
    exact (Finset.mem_filter.mp hi).2 (hy_agree i hiM)
  have hflip : (fun i ↦ if i ∈ E then !z i else z i) = y := by
    funext i
    by_cases h : y i = z i
    · have hiE : i ∉ E := by simp [E, h]
      simp [hiE, h]
    · have hiE : i ∈ E := by simp [E, h]
      simp only [hiE, ↓reduceIte]
      cases hyi : y i <;> cases hzi : z i <;> simp_all
  have hEne : E.Nonempty := by
    by_contra hEempty
    rw [Finset.not_nonempty_iff_eq_empty] at hEempty
    have hyz : y = z := by
      rw [← hflip, hEempty]
      funext i
      simp
    exact hqy (hyz ▸ hz)
  exact ⟨E, hEM, hEne, hflip ▸ hqy⟩

end Papers.arxiv_2608_03824

end
