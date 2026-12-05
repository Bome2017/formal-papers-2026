module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, "On Kahn's flow conjecture",
   arXiv:2609.23595, https://arxiv.org/abs/2609.23595. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23595.WeightedCorrelation
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kahn's Flow Conjecture, Fishburn's Flow Formulation, and Kleitman's Conjecture

Reduction of Kahn's flow conjecture from the Boolean weighted correlation inequality on the
discrete hypercube $\Omega = 2^{[n]}$ (`Finset (Fin n)`), together with Fishburn's upward-flow
formulation for maximal intersecting families, Kleitman's weighted downset conjecture, and a
non-Boolean non-vacuity witness on $2^{[3]}$. All proofs use only standard Lean axioms.

## Main results
- `flowsUpward_iff_downsets`: downset cut characterization of upward flows on $2^{[n]}$.
- `weighted_corr_real`: layer-cake extension of the weighted correlation inequality to monotone
  real-valued functions.
- `kahn_flow_conjecture`: Kahn's flow conjecture ($L_\lambda$ flows upward to $h_+^2$).
- `fishburn_flow_of_maximal_intersecting`: Fishburn's upward-flow formulation for every maximal
  intersecting family.
- `kleitman_conjecture`: Kleitman's weighted downset theorem for intersecting subfamilies.
- `kahn_flow_conjecture_witness_n3`: explicit non-Boolean strictly monotone witness on $2^{[3]}$.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_23595

open scoped BigOperators

variable {n : ℕ}

/-! ### Private Helpers -/

private lemma two_pow_pos_kf (m : ℕ) : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
private lemma two_pow_ne_zero_kf (m : ℕ) : (2 : ℝ) ^ m ≠ 0 := ne_of_gt (two_pow_pos_kf m)

private lemma cov_sum_left {ι : Type*} (s : Finset ι) (F : ι → Finset (Fin n) → ℝ)
    (g : Finset (Fin n) → ℝ) :
    cov (fun x => ∑ i ∈ s, F i x) g = ∑ i ∈ s, cov (F i) g := by
  simp only [cov_def, Finset.sum_mul, expect_sum, Finset.sum_sub_distrib]

private lemma cov_sum_right {ι : Type*} (s : Finset ι) (f : Finset (Fin n) → ℝ)
    (G : ι → Finset (Fin n) → ℝ) :
    cov f (fun x => ∑ i ∈ s, G i x) = ∑ i ∈ s, cov f (G i) := by
  rw [cov_comm, cov_sum_left]
  exact Finset.sum_congr rfl fun _ _ => cov_comm _ _

private lemma sum_orderEmb_diff_ite {m : ℕ} (hm : 0 < m) (v : Fin m ↪o ℝ)
    (j : ℕ) (hj : j < m) :
    ∑ k : Fin (m - 1),
      (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) *
        (if v ⟨k.1, by omega⟩ < v ⟨j, hj⟩ then (1 : ℝ) else 0) =
      v ⟨j, hj⟩ - v ⟨0, hm⟩ := by
  induction j with
  | zero =>
    have hzero : ∀ k : Fin (m - 1), ¬ v ⟨k.1, by omega⟩ < v ⟨0, hm⟩ := fun k => by
      rw [v.lt_iff_lt]
      simp [Fin.lt_def]
    simp [hzero]
  | succ j ih =>
    have hj' : j < m := Nat.lt_of_succ_lt hj
    have hstep : ∀ k : Fin (m - 1),
        (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) *
            (if v ⟨k.1, by omega⟩ < v ⟨j + 1, hj⟩ then (1 : ℝ) else 0) =
          (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) *
              (if v ⟨k.1, by omega⟩ < v ⟨j, hj'⟩ then (1 : ℝ) else 0) +
            if k.1 = j then v ⟨j + 1, hj⟩ - v ⟨j, hj'⟩ else 0 := fun k => by
      simp only [v.lt_iff_lt, Fin.lt_def]
      by_cases hkj : k.1 < j
      · have h1 : k.1 < j + 1 := by omega
        have h2 : k.1 ≠ j := by omega
        simp [hkj, h1, h2]
      · by_cases hkeq : k.1 = j
        · simp [hkeq]
        · have h1 : ¬ k.1 < j + 1 := by omega
          simp [hkj, h1, hkeq]
    simp_rw [hstep, Finset.sum_add_distrib, ih hj']
    have huniq :
        ∑ k : Fin (m - 1), (if k.1 = j then v ⟨j + 1, hj⟩ - v ⟨j, hj'⟩ else 0) =
          v ⟨j + 1, hj⟩ - v ⟨j, hj'⟩ := by
      have hj_lt : j < m - 1 := by omega
      rw [Finset.sum_eq_single ⟨j, hj_lt⟩]
      · simp
      · intro k _ hne
        have : k.1 ≠ j := fun h => hne (Fin.ext h)
        simp [this]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [huniq]
    ring

private lemma sum_orderEmb_abs_sq {m : ℕ} (hm : 0 < m) (v : Fin m ↪o ℝ)
    {a b : ℝ} (ha : a ∈ Set.range v) (hb : b ∈ Set.range v) :
    ∑ k : Fin (m - 1),
      (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) *
        |(if v ⟨k.1, by omega⟩ < a then (1 : ℝ) else 0) -
          (if v ⟨k.1, by omega⟩ < b then (1 : ℝ) else 0)| ^ 2 =
      |a - b| := by
  have hrep : ∀ c ∈ Set.range v,
      ∑ k : Fin (m - 1),
        (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) *
          (if v ⟨k.1, by omega⟩ < c then (1 : ℝ) else 0) =
        c - v ⟨0, hm⟩ := by
    rintro c ⟨⟨j, hj⟩, rfl⟩
    exact sum_orderEmb_diff_ite hm v j hj
  have hle : ∀ {x y : ℝ}, x ∈ Set.range v → y ∈ Set.range v → x ≤ y →
      ∑ k : Fin (m - 1),
        (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) *
          |(if v ⟨k.1, by omega⟩ < x then (1 : ℝ) else 0) -
            (if v ⟨k.1, by omega⟩ < y then (1 : ℝ) else 0)| ^ 2 =
        y - x := by
    intro x y hx hy hxy
    have hpt : ∀ k : Fin (m - 1),
        |(if v ⟨k.1, by omega⟩ < x then (1 : ℝ) else 0) -
            (if v ⟨k.1, by omega⟩ < y then (1 : ℝ) else 0)| ^ 2 =
          (if v ⟨k.1, by omega⟩ < y then (1 : ℝ) else 0) -
            (if v ⟨k.1, by omega⟩ < x then (1 : ℝ) else 0) := fun k => by
      by_cases hkx : v ⟨k.1, by omega⟩ < x
      · have hky : v ⟨k.1, by omega⟩ < y := lt_of_lt_of_le hkx hxy
        simp [hkx, hky]
      · by_cases hky : v ⟨k.1, by omega⟩ < y <;> simp [hkx, hky]
    simp_rw [hpt, mul_sub, Finset.sum_sub_distrib, hrep y hy, hrep x hx]
    ring
  rcases le_total a b with hab | hba
  · rw [hle ha hb hab, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  · have hsym :
        ∑ k : Fin (m - 1),
            (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) *
              |(if v ⟨k.1, by omega⟩ < a then (1 : ℝ) else 0) -
                (if v ⟨k.1, by omega⟩ < b then (1 : ℝ) else 0)| ^ 2 =
          ∑ k : Fin (m - 1),
            (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) *
              |(if v ⟨k.1, by omega⟩ < b then (1 : ℝ) else 0) -
                (if v ⟨k.1, by omega⟩ < a then (1 : ℝ) else 0)| ^ 2 :=
      Finset.sum_congr rfl fun _ _ => by rw [abs_sub_comm]
    rw [hsym, hle hb ha hba, abs_of_nonneg (sub_nonneg.mpr hba)]

private lemma kahnWeight_nonneg {lam : Finset (Fin n) → Fin n → ℝ}
    (hlam_nonneg : ∀ T : Finset (Fin n), T.Nonempty → ∀ i ∈ T, 0 ≤ lam T i) (i : Fin n) :
    0 ≤ kahnWeight lam i := by
  rw [kahnWeight_def]
  exact Finset.sum_nonneg fun T hT => by
    have hiT : i ∈ T := (Finset.mem_filter.mp hT).2
    exact hlam_nonneg T ⟨i, hiT⟩ i hiT

private lemma sum_kahnWeight_eq_expect_sq {h : Finset (Fin n) → ℝ}
    {lam : Finset (Fin n) → Fin n → ℝ} (hh_ant : IsAntipodal h)
    (hlam_sum : ∀ T : Finset (Fin n), T.Nonempty → ∑ i ∈ T, lam T i = fourierCoeff h T ^ 2) :
    ∑ i : Fin n, kahnWeight lam i = expect (fun x => h x ^ 2) := by
  calc
    ∑ i : Fin n, kahnWeight lam i
        = ∑ i : Fin n, ∑ T : Finset (Fin n), if i ∈ T then lam T i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [kahnWeight_def, Finset.sum_filter]
    _ = ∑ T : Finset (Fin n), ∑ i : Fin n, if i ∈ T then lam T i else 0 := Finset.sum_comm
    _ = ∑ T : Finset (Fin n), ∑ i ∈ T, lam T i := by
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ T ∈ Finset.univ.filter (· ≠ (∅ : Finset (Fin n))), fourierCoeff h T ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T = ∅
      · subst hT; simp
      · simp [hT, hlam_sum T (Finset.nonempty_iff_ne_empty.mpr hT)]
    _ = expect (fun x => h x ^ 2) := hh_ant.sum_nonempty_fourierCoeff_sq

private lemma maximal_intersecting_isUpperSet {B : Finset (Finset (Fin n))}
    (hB_max : Maximal (fun F : Finset (Finset (Fin n)) =>
      (F : Set (Finset (Fin n))).Intersecting) B) :
    IsUpperSet (B : Set (Finset (Fin n))) := by
  have hB_int : (B : Set (Finset (Fin n))).Intersecting := hB_max.prop
  intro x y hxy hx
  simp only [Finset.mem_coe] at hx ⊢
  have hsub : x ⊆ y := hxy
  have hins_int : ((insert y B : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Intersecting := by
    intro a ha b hb hdisj
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | haB <;> rcases hb with rfl | hbB
    · exact hB_int hx hx (hdisj.mono hsub hsub)
    · exact hB_int hx hbB (hdisj.mono_left hsub)
    · exact hB_int haB hx (hdisj.mono_right hsub)
    · exact hB_int haB hbB hdisj
  have hle : insert y B ⊆ B := hB_max.le_of_ge hins_int (Finset.subset_insert y B)
  exact hle (Finset.mem_insert_self y B)

private lemma maximal_intersecting_mem_iff_compl_notMem (hn : 0 < n)
    {B : Finset (Finset (Fin n))}
    (hB_max : Maximal (fun F : Finset (Finset (Fin n)) =>
      (F : Set (Finset (Fin n))).Intersecting) B)
    (x : Finset (Fin n)) : x ∈ B ↔ xᶜ ∉ B := by
  have hB_int : (B : Set (Finset (Fin n))).Intersecting := hB_max.prop
  have hB_up : IsUpperSet (B : Set (Finset (Fin n))) := maximal_intersecting_isUpperSet hB_max
  refine ⟨fun hx => Finset.mem_coe.not.mp (hB_int.compl_notMem (Finset.mem_coe.mpr hx)),
    fun hxc => ?_⟩
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have huniv_mem : (Finset.univ : Finset (Fin n)) ∈ B := by
    have hins_int : ((insert Finset.univ B : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))).Intersecting := by
      intro a ha b hb hdisj
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | haB <;> rcases hb with rfl | hbB
      · obtain ⟨i, hi⟩ := huniv_ne
        exact Finset.disjoint_left.mp hdisj hi hi
      · have hbe : b = ∅ :=
          Finset.eq_empty_of_forall_notMem fun i hi =>
            Finset.disjoint_left.mp hdisj (Finset.mem_univ i) hi
        exact hB_int hbB hbB (by simp [hbe])
      · have hae : a = ∅ :=
          Finset.eq_empty_of_forall_notMem fun i hi =>
            Finset.disjoint_right.mp hdisj (Finset.mem_univ i) hi
        exact hB_int haB haB (by simp [hae])
      · exact hB_int haB hbB hdisj
    exact hB_max.le_of_ge hins_int (Finset.subset_insert _ B) (Finset.mem_insert_self _ B)
  have hins_int : ((insert x B : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Intersecting := by
    intro a ha b hb hdisj
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with ha_eq | haB <;> rcases hb with hb_eq | hbB
    · rw [ha_eq, hb_eq] at hdisj
      have hxe : x = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i hi => Finset.disjoint_left.mp hdisj hi hi
      have hxcu : xᶜ = Finset.univ := by rw [hxe]; simp
      exact hxc (hxcu ▸ huniv_mem)
    · rw [ha_eq] at hdisj
      have hsub : b ⊆ xᶜ := Finset.subset_compl_iff_disjoint_left.mpr hdisj
      exact hxc (hB_up hsub hbB)
    · rw [hb_eq] at hdisj
      have hsub : a ⊆ xᶜ := Finset.subset_compl_iff_disjoint_right.mpr hdisj
      exact hxc (hB_up hsub haB)
    · exact hB_int haB hbB hdisj
  exact hB_max.le_of_ge hins_int (Finset.subset_insert x B) (Finset.mem_insert_self x B)

/-! ### Flow–Cut Duality on the Hypercube -/

/-- Downset cut characterization of upward flows on the discrete hypercube $2^{[n]}$: nonnegative
functions $p, q : 2^{[n]} \to \mathbb{R}_{\ge 0}$ satisfy `FlowsUpward p q` if and only if they
have equal total mass and $\sum_{x \in \mathcal{D}} q(x) \le \sum_{x \in \mathcal{D}} p(x)$ for
every downset $\mathcal{D} \subseteq 2^{[n]}$. -/
theorem flowsUpward_iff_downsets {n : ℕ} {p q : Finset (Fin n) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    FlowsUpward p q ↔
      (∑ x, p x = ∑ x, q x) ∧
        ∀ D : Finset (Finset (Fin n)),
          IsLowerSet (D : Set (Finset (Fin n))) → ∑ x ∈ D, q x ≤ ∑ x ∈ D, p x := by
  rw [flowsUpward_def, TauCeti.exists_isEdgeSupportedCoupling_iff hp hq]
  constructor
  · rintro ⟨hsum, hhall⟩
    refine ⟨hsum, fun D hD => ?_⟩
    have hclosed : ∀ x ∈ Dᶜ, ∀ y : Finset (Fin n), x ⊆ y → y ∈ Dᶜ := by
      intro x hx y hxy
      rw [Finset.mem_compl] at hx ⊢
      intro hy
      exact hx (hD hxy hy)
    have hcompl := hhall Dᶜ Dᶜ hclosed
    have hp_tot := Finset.sum_compl_add_sum D p
    have hq_tot := Finset.sum_compl_add_sum D q
    linarith
  · rintro ⟨hsum, hdown⟩
    refine ⟨hsum, fun A B hAB => ?_⟩
    let U : Finset (Finset (Fin n)) := Finset.univ.filter fun y => ∃ x ∈ A, x ⊆ y
    have hAU : A ⊆ U := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨x, hx, Finset.Subset.refl x⟩⟩
    have hUB : U ⊆ B := fun y hy => by
      obtain ⟨x, hxA, hxy⟩ := (Finset.mem_filter.mp hy).2
      exact hAB x hxA y hxy
    have hD_low : IsLowerSet ((Uᶜ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
      intro y₁ y₂ hle hy₁
      simp only [Finset.mem_coe, Finset.mem_compl] at hy₁ ⊢
      intro hy₂
      obtain ⟨x, hxA, hxy₂⟩ := (Finset.mem_filter.mp hy₂).2
      exact hy₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ y₁, ⟨x, hxA, hxy₂.trans hle⟩⟩)
    have hUc := hdown Uᶜ hD_low
    have hp_tot := Finset.sum_compl_add_sum U p
    have hq_tot := Finset.sum_compl_add_sum U q
    have hU_le : ∑ x ∈ U, p x ≤ ∑ y ∈ U, q y := by linarith
    have hA_le : ∑ x ∈ A, p x ≤ ∑ x ∈ U, p x :=
      Finset.sum_le_sum_of_subset_of_nonneg hAU fun x _ _ => hp x
    have hB_ge : ∑ y ∈ U, q y ≤ ∑ y ∈ B, q y :=
      Finset.sum_le_sum_of_subset_of_nonneg hUB fun y _ _ => hq y
    linarith

/-! ### Real-Valued Weighted Correlation Inequality -/

/-- Layer-cake extension of the weighted correlation inequality to any monotone real-valued
function $f : 2^{[n]} \to \mathbb{R}$ and monotone antipodal $h : 2^{[n]} \to \mathbb{R}$:
$\frac{1}{4}\sum_T \widehat{h}(T)^2 \mathcal{E}_T^{(1)}(f) \le \mathrm{Cov}(f, h_+^2)$. -/
theorem weighted_corr_real {n : ℕ} {f h : Finset (Fin n) → ℝ}
    (hf_mono : Monotone f) (hh_mono : Monotone h) (hh_ant : IsAntipodal h) :
    (1 / 4 : ℝ) * ∑ T : Finset (Fin n), fourierCoeff h T ^ 2 * flipEnergy 1 T f ≤
      cov f (fun x => posPart h x ^ 2) := by
  let S : Finset ℝ := Finset.univ.image f
  have hm : 0 < S.card :=
    Finset.card_pos.mpr ⟨f ∅, Finset.mem_image_of_mem f (Finset.mem_univ ∅)⟩
  let v : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have hrange : ∀ x : Finset (Fin n), f x ∈ Set.range v := fun x => by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ x))
  let w : Fin (S.card - 1) → ℝ := fun k => v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩
  let layer : Fin (S.card - 1) → Finset (Fin n) → ℝ :=
    fun k x => if v ⟨k.1, by omega⟩ < f x then 1 else 0
  have hw_nonneg : ∀ k : Fin (S.card - 1), 0 ≤ w k := fun k =>
    sub_nonneg.mpr (v.monotone (show (⟨k.1, by omega⟩ : Fin S.card) ≤ ⟨k.1 + 1, by omega⟩ by
      simp [Fin.le_def]))
  have hlayer_bool : ∀ k : Fin (S.card - 1), IsBoolValued (layer k) := fun k =>
    isBoolValued_iff.mpr fun x => by
      dsimp only [layer]
      split_ifs <;> simp
  have hlayer_mono : ∀ k : Fin (S.card - 1), Monotone (layer k) := fun k x y hxy => by
    dsimp only [layer]
    by_cases hx : v ⟨k.1, by omega⟩ < f x
    · have hy : v ⟨k.1, by omega⟩ < f y := lt_of_lt_of_le hx (hf_mono hxy)
      simp [hx, hy]
    · by_cases hy : v ⟨k.1, by omega⟩ < f y <;> simp [hx, hy]
  have hf_decomp : f = fun x => (∑ k : Fin (S.card - 1), w k * layer k x) + v ⟨0, hm⟩ := by
    funext x
    obtain ⟨⟨j, hj⟩, hjx⟩ := hrange x
    have htel := sum_orderEmb_diff_ite hm v j hj
    have hsum : ∑ k : Fin (S.card - 1), w k * layer k x = f x - v ⟨0, hm⟩ := by
      simpa only [w, layer, hjx] using htel
    linarith
  have hflip_decomp : ∀ T : Finset (Fin n),
      flipEnergy 1 T f = ∑ k : Fin (S.card - 1), w k * flipEnergy 2 T (layer k) := fun T => by
    rw [flipEnergy_def]
    have hpt : (fun x : Finset (Fin n) => |f x - f (symmDiff x T)| ^ 1) =
        fun x => ∑ k : Fin (S.card - 1), w k * |layer k x - layer k (symmDiff x T)| ^ 2 := by
      funext x
      rw [pow_one]
      exact (sum_orderEmb_abs_sq hm v (hrange x) (hrange (symmDiff x T))).symm
    rw [hpt, expect_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [expect_smul, flipEnergy_def]
  have hlhs :
      (1 / 4 : ℝ) * ∑ T : Finset (Fin n), fourierCoeff h T ^ 2 * flipEnergy 1 T f =
        ∑ k : Fin (S.card - 1), w k * ((1 / 4 : ℝ) * energy h (layer k)) := by
    have hsum_filt :
        ∑ T : Finset (Fin n), fourierCoeff h T ^ 2 * flipEnergy 1 T f =
          ∑ T ∈ Finset.univ.filter (· ≠ (∅ : Finset (Fin n))),
            fourierCoeff h T ^ 2 * flipEnergy 1 T f := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T = ∅
      · subst hT; simp [hh_ant.fourierCoeff_empty]
      · simp [hT]
    rw [hsum_filt]
    simp_rw [hflip_decomp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [energy_def, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => by ring
  have hrhs :
      cov f (fun x => posPart h x ^ 2) =
        ∑ k : Fin (S.card - 1), w k * cov (layer k) (fun x => posPart h x ^ 2) := by
    conv_lhs => rw [hf_decomp]
    rw [cov_add_const_left, cov_sum_left]
    exact Finset.sum_congr rfl fun k _ => cov_smul_left _ _ _
  rw [hlhs, hrhs]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left
      (weighted_corr_boolean (hlayer_bool k) (hlayer_mono k) hh_mono hh_ant) (hw_nonneg k)

/-! ### Kahn's Flow Conjecture -/

/-- **Kahn's flow conjecture**: for any monotone antipodal $h : 2^{[n]} \to \mathbb{R}$ and any
nonnegative decomposition $\sum_{i \in T} \lambda_T(i) = \widehat{h}(T)^2$ for nonempty
$T \subseteq [n]$, the linear function $L_\lambda(x) = \sum_i \lambda_i x_i$ flows upward to
$h_+^2$. -/
theorem kahn_flow_conjecture {n : ℕ} {h : Finset (Fin n) → ℝ}
    {lam : Finset (Fin n) → Fin n → ℝ}
    (hh_mono : Monotone h) (hh_ant : IsAntipodal h)
    (hlam_nonneg : ∀ T : Finset (Fin n), T.Nonempty → ∀ i ∈ T, 0 ≤ lam T i)
    (hlam_sum : ∀ T : Finset (Fin n), T.Nonempty → ∑ i ∈ T, lam T i = fourierCoeff h T ^ 2) :
    FlowsUpward (kahnLinear lam) (fun x => posPart h x ^ 2) := by
  have hp_nonneg : ∀ x, 0 ≤ kahnLinear lam x := fun x => by
    rw [kahnLinear_def]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (kahnWeight_nonneg hlam_nonneg i) ?_
    rw [coordIndicator_apply]
    split_ifs <;> norm_num
  have hq_nonneg : ∀ x, 0 ≤ posPart h x ^ 2 := fun x => sq_nonneg _
  have hexp_eq : expect (kahnLinear lam) = expect (fun x => posPart h x ^ 2) := by
    have hlin : expect (kahnLinear lam) = (1 / 2 : ℝ) * ∑ i : Fin n, kahnWeight lam i := by
      have hdef : kahnLinear lam = fun x => ∑ i : Fin n, kahnWeight lam i * coordIndicator i x :=
        funext (kahnLinear_def lam)
      rw [hdef, expect_sum]
      simp_rw [expect_smul, expect_coordIndicator, ← Finset.sum_mul]
      ring
    rw [hlin, sum_kahnWeight_eq_expect_sq hh_ant hlam_sum,
      hh_ant.expect_sq_eq_two_mul_expect_posPart_sq]
    ring
  have hsum_eq : ∑ x : Finset (Fin n), kahnLinear lam x =
      ∑ x : Finset (Fin n), posPart h x ^ 2 := by
    have h2n := two_pow_ne_zero_kf n
    rw [expect_def, expect_def] at hexp_eq
    have hmul := congrArg (· * (2 : ℝ) ^ n) hexp_eq
    rwa [div_mul_cancel₀ _ h2n, div_mul_cancel₀ _ h2n] at hmul
  have hcov_le : ∀ f : Finset (Fin n) → ℝ, Monotone f →
      cov f (kahnLinear lam) ≤ cov f (fun x => posPart h x ^ 2) := by
    intro f hf_mono
    have h1 : cov f (kahnLinear lam) =
        (1 / 4 : ℝ) * ∑ T : Finset (Fin n), ∑ i ∈ T, lam T i * flipEnergy 1 {i} f := by
      have hdef : kahnLinear lam = fun x => ∑ i : Fin n, kahnWeight lam i * coordIndicator i x :=
        funext (kahnLinear_def lam)
      rw [hdef, cov_sum_right]
      simp_rw [cov_smul_right, cov_coordIndicator hf_mono]
      calc
        ∑ i : Fin n, kahnWeight lam i * ((1 / 4 : ℝ) * flipEnergy 1 {i} f)
            = (1 / 4 : ℝ) * ∑ i : Fin n,
                ∑ T : Finset (Fin n), (if i ∈ T then lam T i else 0) * flipEnergy 1 {i} f := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [kahnWeight_def, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun T _ => by ring
        _ = (1 / 4 : ℝ) * ∑ T : Finset (Fin n),
              ∑ i : Fin n, (if i ∈ T then lam T i else 0) * flipEnergy 1 {i} f := by
          congr 1
          exact Finset.sum_comm
        _ = (1 / 4 : ℝ) * ∑ T : Finset (Fin n), ∑ i ∈ T, lam T i * flipEnergy 1 {i} f := by
          congr 1
          refine Finset.sum_congr rfl fun T _ => ?_
          simp_rw [ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
    have h2 : (1 / 4 : ℝ) * ∑ T : Finset (Fin n), ∑ i ∈ T, lam T i * flipEnergy 1 {i} f ≤
        (1 / 4 : ℝ) * ∑ T : Finset (Fin n), fourierCoeff h T ^ 2 * flipEnergy 1 T f := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => ?_) (by norm_num)
      by_cases hT : T = ∅
      · subst hT; simp [hh_ant.fourierCoeff_empty]
      · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
        calc
          ∑ i ∈ T, lam T i * flipEnergy 1 {i} f
              ≤ ∑ i ∈ T, lam T i * flipEnergy 1 T f :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left
                (flipEnergy_ge_singleton hf_mono (Or.inl rfl) hi) (hlam_nonneg T hTne i hi)
          _ = (∑ i ∈ T, lam T i) * flipEnergy 1 T f := (Finset.sum_mul _ _ _).symm
          _ = fourierCoeff h T ^ 2 * flipEnergy 1 T f := by rw [hlam_sum T hTne]
    exact (h1.le.trans h2).trans (weighted_corr_real hf_mono hh_mono hh_ant)
  rw [flowsUpward_iff_downsets hp_nonneg hq_nonneg]
  refine ⟨hsum_eq, fun D hD => ?_⟩
  let f : Finset (Fin n) → ℝ := fun x => 1 - indicator D x
  have hf_mono : Monotone f := by
    intro x y hxy
    dsimp only [f]
    by_cases hy : y ∈ D
    · have hx : x ∈ D := hD hxy hy
      simp [indicator_apply, hx, hy]
    · by_cases hx : x ∈ D <;> simp [indicator_apply, hx, hy]
  have hcov := hcov_le f hf_mono
  rw [cov_def, cov_def, hexp_eq] at hcov
  have hexp_le : expect (fun x => f x * kahnLinear lam x) ≤
      expect (fun x => f x * posPart h x ^ 2) := by linarith
  have hexp_D : ∀ g : Finset (Fin n) → ℝ,
      expect (fun x => f x * g x) = expect g - expect (fun x => indicator D x * g x) := fun g => by
    rw [show (fun x => f x * g x) = fun x => g x - indicator D x * g x from
      funext fun x => by dsimp only [f]; ring, expect_sub]
  rw [hexp_D (kahnLinear lam), hexp_D (fun x => posPart h x ^ 2), hexp_eq] at hexp_le
  have hD_exp : expect (fun x => indicator D x * posPart h x ^ 2) ≤
      expect (fun x => indicator D x * kahnLinear lam x) := by linarith
  have hsum_ind : ∀ g : Finset (Fin n) → ℝ,
      ∑ x : Finset (Fin n), indicator D x * g x = ∑ x ∈ D, g x := fun g => by
    simp only [indicator_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [expect_def, expect_def, hsum_ind, hsum_ind] at hD_exp
  have h2pos := two_pow_pos_kf n
  exact (div_le_div_iff_of_pos_right h2pos).mp hD_exp

/-! ### Fishburn's Flow Formulation and Kleitman's Conjecture -/

/-- **Fishburn's flow formulation**: for every maximal intersecting family
$\mathcal{B} \subseteq 2^{[n]}$ ($n > 0$), there exist weights $c_i \ge 0$ with $\sum_i c_i = 1$
such that $\sum_i c_i x_i$ flows upward to $1_{\mathcal{B}}$. -/
theorem fishburn_flow_of_maximal_intersecting {n : ℕ} (hn : 0 < n)
    {B : Finset (Finset (Fin n))}
    (hB_max : Maximal (fun F : Finset (Finset (Fin n)) =>
      (F : Set (Finset (Fin n))).Intersecting) B) :
    ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧
      FlowsUpward (fun x => ∑ i, c i * coordIndicator i x) (indicator B) := by
  have hB_up : IsUpperSet (B : Set (Finset (Fin n))) := maximal_intersecting_isUpperSet hB_max
  have hB_ant : ∀ x : Finset (Fin n), x ∈ B ↔ xᶜ ∉ B :=
    maximal_intersecting_mem_iff_compl_notMem hn hB_max
  let h : Finset (Fin n) → ℝ := fun x => 2 * indicator B x - 1
  have hh_mono : Monotone h := by
    intro x y hxy
    dsimp only [h]
    by_cases hx : x ∈ B
    · have hy : y ∈ B := hB_up hxy hx
      simp [indicator_apply, hx, hy]
    · by_cases hy : y ∈ B <;> simp [indicator_apply, hx, hy]
  have hh_ant : IsAntipodal h := by
    rw [isAntipodal_iff]
    intro x
    dsimp only [h]
    by_cases hx : x ∈ B
    · have hxc : xᶜ ∉ B := (hB_ant x).mp hx
      simp [indicator_apply, hx, hxc]; norm_num
    · have hxc : xᶜ ∈ B := by
        by_contra hnot
        exact hx ((hB_ant x).mpr hnot)
      simp [indicator_apply, hx, hxc]; norm_num
  have hpos_eq : (fun x => posPart h x ^ 2) = indicator B := by
    funext x
    dsimp only [h]
    by_cases hx : x ∈ B <;> simp [posPart_apply, indicator_apply, hx]; norm_num
  have hsq_eq : (fun x => h x ^ 2) = fun _ => (1 : ℝ) := by
    funext x
    dsimp only [h]
    by_cases hx : x ∈ B <;> simp [indicator_apply, hx]; norm_num
  let lam : Finset (Fin n) → Fin n → ℝ :=
    fun T _ => fourierCoeff h T ^ 2 / (T.card : ℝ)
  have hlam_nonneg : ∀ T : Finset (Fin n), T.Nonempty → ∀ i ∈ T, 0 ≤ lam T i :=
    fun T _ _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hlam_sum : ∀ T : Finset (Fin n), T.Nonempty →
      ∑ i ∈ T, lam T i = fourierCoeff h T ^ 2 := fun T hT => by
    dsimp only [lam]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hT)
    exact mul_div_cancel₀ _ hcard
  have hflow := kahn_flow_conjecture hh_mono hh_ant hlam_nonneg hlam_sum
  rw [hpos_eq] at hflow
  refine ⟨kahnWeight lam, kahnWeight_nonneg hlam_nonneg, ?_, ?_⟩
  · rw [sum_kahnWeight_eq_expect_sq hh_ant hlam_sum, hsq_eq, expect_const]
  · simpa only [funext (kahnLinear_def lam)] using hflow

/-- **Kleitman's conjecture**: for every downset $\mathcal{D} \subseteq 2^{[n]}$ ($n > 0$),
every nonnegative non-increasing weight function $w : 2^{[n]} \to \mathbb{R}_{\ge 0}$, and every
intersecting subfamily $\mathcal{I} \subseteq \mathcal{D}$, there exists $i \in [n]$ with
$\sum_{x \in \mathcal{I}} w(x) \le \sum_{x \in \mathcal{D}(i)} w(x)$. -/
theorem kleitman_conjecture {n : ℕ} (hn : 0 < n)
    {D I : Finset (Finset (Fin n))} {w : Finset (Fin n) → ℝ}
    (hD : IsLowerSet (D : Set (Finset (Fin n))))
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_anti : Antitone w)
    (hID : I ⊆ D) (hI : (I : Set (Finset (Fin n))).Intersecting) :
    ∃ i : Fin n, ∑ x ∈ I, w x ≤ ∑ x ∈ downsetStar D i, w x := by
  have : Nontrivial (Finset (Fin n)) := ⟨⟨∅, Finset.univ, by
    intro heq
    have : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := heq ▸ Finset.mem_univ _
    exact Finset.notMem_empty _ this⟩⟩
  obtain ⟨B, hIB, hB_card, hB_int⟩ := hI.exists_card_eq
  have hB_max : Maximal (fun F : Finset (Finset (Fin n)) =>
      (F : Set (Finset (Fin n))).Intersecting) B := by
    refine ⟨hB_int, fun F hF_int hBF => ?_⟩
    have hF_card : 2 * F.card ≤ Fintype.card (Finset (Fin n)) := by
      have hdisj := hF_int.disjoint_map_compl
      have hle : (F ∪ F.map ⟨compl, compl_injective⟩).card ≤ Fintype.card (Finset (Fin n)) :=
        Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hle
      omega
    have hle_card : F.card ≤ B.card := by omega
    exact (Finset.eq_of_subset_of_card_le hBF hle_card).symm.subset
  obtain ⟨c, hc_nonneg, hc_sum, hflow⟩ := fishburn_flow_of_maximal_intersecting hn hB_max
  obtain ⟨β, hβ_nonneg, hβ_supp, hβ_left, hβ_right⟩ := flowsUpward_iff.mp hflow
  let w' : Finset (Fin n) → ℝ := fun x => if x ∈ D then w x else 0
  have hw'_nonneg : ∀ x, 0 ≤ w' x := fun x => by
    dsimp only [w']
    split_ifs
    · exact hw_nonneg x
    · exact le_rfl
  have hw'_anti : Antitone w' := by
    intro x y hxy
    dsimp only [w']
    by_cases hy : y ∈ D
    · have hx : x ∈ D := hD hxy hy
      simp only [hx, hy, ↓reduceIte]
      exact hw_anti hxy
    · simp only [hy, ↓reduceIte]
      split_ifs
      · exact hw_nonneg x
      · exact le_rfl
  have havg : ∑ x ∈ I, w x ≤ ∑ i : Fin n, c i * ∑ x ∈ downsetStar D i, w x := by
    calc
      ∑ x ∈ I, w x = ∑ x ∈ I, w' x := Finset.sum_congr rfl fun x hx => by
        simp [w', hID hx]
      _ ≤ ∑ x ∈ B, w' x := Finset.sum_le_sum_of_subset_of_nonneg hIB fun x _ _ => hw'_nonneg x
      _ = ∑ y : Finset (Fin n), indicator B y * w' y := by
        simp only [indicator_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ y : Finset (Fin n), (∑ x : Finset (Fin n), β x y) * w' y := by
        refine Finset.sum_congr rfl fun y _ => by rw [hβ_right y]
      _ = ∑ y : Finset (Fin n), ∑ x : Finset (Fin n), β x y * w' y := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
      _ ≤ ∑ y : Finset (Fin n), ∑ x : Finset (Fin n), β x y * w' x := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ?_
        by_cases hxy : x ⊆ y
        · exact mul_le_mul_of_nonneg_left (hw'_anti hxy) (hβ_nonneg x y)
        · rw [hβ_supp x y hxy, zero_mul, zero_mul]
      _ = ∑ x : Finset (Fin n), ∑ y : Finset (Fin n), β x y * w' x := Finset.sum_comm
      _ = ∑ x : Finset (Fin n), (∑ i : Fin n, c i * coordIndicator i x) * w' x := by
        refine Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hβ_left x]
      _ = ∑ x : Finset (Fin n), ∑ i : Fin n, c i * (coordIndicator i x * w' x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin n, ∑ x : Finset (Fin n), c i * (coordIndicator i x * w' x) := Finset.sum_comm
      _ = ∑ i : Fin n, c i * ∑ x ∈ downsetStar D i, w x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        have hterm : ∀ x : Finset (Fin n),
            coordIndicator i x * w' x = if x ∈ downsetStar D i then w x else 0 := fun x => by
          by_cases hxD : x ∈ D <;> by_cases hix : i ∈ x <;>
            simp [w', coordIndicator_apply, mem_downsetStar, hxD, hix]
        simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun i => ∑ x ∈ downsetStar D i, w x) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨i₀, havg.trans ?_⟩
  calc
    ∑ i : Fin n, c i * ∑ x ∈ downsetStar D i, w x
        ≤ ∑ i : Fin n, c i * ∑ x ∈ downsetStar D i₀, w x :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hi₀_max i (Finset.mem_univ i)) (hc_nonneg i)
    _ = (∑ i : Fin n, c i) * ∑ x ∈ downsetStar D i₀, w x := (Finset.sum_mul _ _ _).symm
    _ = ∑ x ∈ downsetStar D i₀, w x := by rw [hc_sum, one_mul]

/-! ### Non-Vacuity Witness on $2^{[3]}$ -/

/-- Non-vacuity witness for `kahn_flow_conjecture` on $2^{[3]}$: the strictly monotone antipodal
function $h(x) = 2|x| - 3$ is genuinely non-Boolean ($h([3]) = 3$) and, paired with uniform
Fourier weights, satisfies every hypothesis and the upward-flow conclusion of
`kahn_flow_conjecture`. -/
theorem kahn_flow_conjecture_witness_n3 :
    ∃ (h : Finset (Fin 3) → ℝ) (lam : Finset (Fin 3) → Fin 3 → ℝ),
      StrictMono h ∧ IsAntipodal h ∧ h Finset.univ = 3 ∧
      (∀ T : Finset (Fin 3), T.Nonempty → ∀ i ∈ T, 0 ≤ lam T i) ∧
      (∀ T : Finset (Fin 3), T.Nonempty → ∑ i ∈ T, lam T i = fourierCoeff h T ^ 2) ∧
      FlowsUpward (kahnLinear lam) (fun x => posPart h x ^ 2) := by
  let h : Finset (Fin 3) → ℝ := fun x => 2 * (x.card : ℝ) - 3
  let lam : Finset (Fin 3) → Fin 3 → ℝ := fun T _ => fourierCoeff h T ^ 2 / (T.card : ℝ)
  have hh_strict : StrictMono h := fun x y hxy => by
    dsimp only [h]
    have hlt : (x.card : ℝ) < (y.card : ℝ) := Nat.cast_lt.mpr (Finset.card_lt_card hxy)
    linarith
  have hh_ant : IsAntipodal h := by
    rw [isAntipodal_iff]
    intro x
    dsimp only [h]
    have hcard : x.card + xᶜ.card = 3 := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have hreal : (x.card : ℝ) + (xᶜ.card : ℝ) = 3 := by exact_mod_cast hcard
    linarith
  have hh_univ : h Finset.univ = 3 := by
    dsimp only [h]
    norm_num
  have hlam_nonneg : ∀ T : Finset (Fin 3), T.Nonempty → ∀ i ∈ T, 0 ≤ lam T i :=
    fun T _ _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hlam_sum : ∀ T : Finset (Fin 3), T.Nonempty →
      ∑ i ∈ T, lam T i = fourierCoeff h T ^ 2 := fun T hT => by
    dsimp only [lam]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hT)
    exact mul_div_cancel₀ _ hcard
  exact ⟨h, lam, hh_strict, hh_ant, hh_univ, hlam_nonneg, hlam_sum,
    kahn_flow_conjecture hh_strict.monotone hh_ant hlam_nonneg hlam_sum⟩

end Papers.arxiv_2609_23595

end
end
