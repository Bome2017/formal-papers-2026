module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Yarovaya, "Supercritical Branching
   Random Walks on Nested Lattices", arXiv:2610.27129, https://arxiv.org/abs/2610.27129.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27129.NestedWalk

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2610_27129.CubeIntegral

/-!
# Small-Frequency Asymptotics of the Fourier Symbol under Regular Heavy Tails

This module establishes two-sided `|θ| ^ α` small-frequency bounds on `-ϕ_d(θ)` on the Fourier
cube `[-π, π] ^ d` when the symmetric irreducible lattice random walk satisfies the regular
heavy-tail condition `\eqref{HT}` with index `α ∈ (0, 2)`.

## Main declarations

- `Papers.arxiv_2610_27129.fourierSymbol_bounds_of_hasHeavyTail`: existence of positive constants
  `c, C > 0` such that
  `c * (∑ i, θ i ^ 2) ^ (α / 2) ≤ -fourierSymbol A θ ≤ C * (∑ i, θ i ^ 2) ^ (α / 2)`
  for all `θ ∈ [-π, π] ^ d`.

## Source correspondence

- `Nestedlattices.tex` (`arXiv:2610.27129`, Sections 2–3,
  `\eqref{HT}` and `\eqref{Glambda0}`): two-sided `|θ| ^ α` asymptotics of `-ϕ_d(θ)` near
  `θ = 0` under regular heavy-tailed jump intensities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_27129

open scoped BigOperators

/-! ### Dyadic `ℓ^∞` shells on `ℤ ^ d` -/

section ShellDecomposition

/-- Central `ℓ^∞` box `{x : Fin d → ℤ | ∀ i, |x i| < 2 ^ k₀}`. -/
private def centralBox (d k₀ : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦
    Finset.Icc (-((2 ^ k₀ : ℕ) : ℤ) + 1) (((2 ^ k₀ : ℕ) : ℤ) - 1)

private lemma mem_centralBox_iff {d k₀ : ℕ} {x : Fin d → ℤ} :
    x ∈ centralBox d k₀ ↔ ∀ i : Fin d, |x i| < ((2 ^ k₀ : ℕ) : ℤ) := by
  simp only [centralBox, Fintype.mem_piFinset, Finset.mem_Icc]
  refine forall_congr' fun i ↦ ?_
  rw [abs_lt]
  constructor <;> omega

/-- Dyadic `ℓ^∞` shell `{x : Fin d → ℤ | (∀ i, |x i| < 2 ^ (k + 1)) ∧ (∃ i, 2 ^ k ≤ |x i|)}`. -/
private def infShell (d k : ℕ) : Finset (Fin d → ℤ) :=
  (centralBox d (k + 1)).filter fun x ↦ ∃ i : Fin d, ((2 ^ k : ℕ) : ℤ) ≤ |x i|

private lemma mem_infShell_iff {d k : ℕ} {x : Fin d → ℤ} :
    x ∈ infShell d k ↔
      (∀ i : Fin d, |x i| < ((2 ^ (k + 1) : ℕ) : ℤ)) ∧ ∃ i : Fin d, ((2 ^ k : ℕ) : ℤ) ≤ |x i| := by
  simp [infShell, mem_centralBox_iff]

private lemma infShell_card_le (d k : ℕ) :
    ((infShell d k).card : ℝ) ≤ (4 : ℝ) ^ d * ((2 ^ k : ℕ) : ℝ) ^ (d : ℝ) := by
  have hsub : (infShell d k).card ≤ (centralBox d (k + 1)).card := Finset.card_filter_le _ _
  have hbox : (centralBox d (k + 1)).card ≤ (4 * 2 ^ k) ^ d := by
    simp only [centralBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    refine Nat.pow_le_pow_left ?_ d
    rw [Int.card_Icc]
    have h1 : (1 : ℤ) ≤ ((2 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have hcast : ((infShell d k).card : ℝ) ≤ ((4 * 2 ^ k : ℕ) : ℝ) ^ d := by
    exact_mod_cast hsub.trans hbox
  calc
    ((infShell d k).card : ℝ) ≤ ((4 * 2 ^ k : ℕ) : ℝ) ^ d := hcast
    _ = ((4 : ℝ) * ((2 ^ k : ℕ) : ℝ)) ^ d := by push_cast; rfl
    _ = (4 : ℝ) ^ d * ((2 ^ k : ℕ) : ℝ) ^ d := mul_pow _ _ _
    _ = (4 : ℝ) ^ d * ((2 ^ k : ℕ) : ℝ) ^ (d : ℝ) := by rw [Real.rpow_natCast]

private lemma latticeNormSq_eq_sum {d : ℕ} (x : Fin d → ℤ) :
    latticeNormSq x = ∑ i : Fin d, (x i : ℝ) ^ 2 := rfl

private lemma latticeInner_eq_sum {d : ℕ} (x : Fin d → ℤ) (θ : Fin d → ℝ) :
    latticeInner x θ = ∑ i : Fin d, (x i : ℝ) * θ i := rfl

private lemma latticeEuclidean_norm_sq_eq {d : ℕ} (x : Fin d → ℤ) :
    ‖latticeEuclidean x‖ ^ 2 = latticeNormSq x := by
  rw [latticeEuclidean_norm_sq, latticeNormSq_def]

private lemma infShell_norm_bounds {d k : ℕ} {x : Fin d → ℤ} (hx : x ∈ infShell d k) :
    ((2 ^ k : ℕ) : ℝ) ≤ ‖latticeEuclidean x‖ ∧
      ‖latticeEuclidean x‖ ≤ 2 * Real.sqrt d * ((2 ^ k : ℕ) : ℝ) := by
  obtain ⟨hhi_all, i₀, hlo_i₀⟩ := mem_infShell_iff.mp hx
  have hlo_r : ((2 ^ k : ℕ) : ℝ) ≤ |(x i₀ : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hlo_i₀
  have hsq_lo : ((2 ^ k : ℕ) : ℝ) ^ 2 ≤ ‖latticeEuclidean x‖ ^ 2 := by
    rw [latticeEuclidean_norm_sq_eq, latticeNormSq_eq_sum]
    calc
      ((2 ^ k : ℕ) : ℝ) ^ 2 ≤ |(x i₀ : ℝ)| ^ 2 := pow_le_pow_left₀ (by positivity) hlo_r 2
      _ = (x i₀ : ℝ) ^ 2 := sq_abs _
      _ ≤ ∑ i : Fin d, (x i : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin d ↦ (x i : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  have hlo : ((2 ^ k : ℕ) : ℝ) ≤ ‖latticeEuclidean x‖ := le_of_sq_le_sq hsq_lo (norm_nonneg _)
  have hsq_hi : ‖latticeEuclidean x‖ ^ 2 ≤ (2 * Real.sqrt d * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
    rw [latticeEuclidean_norm_sq_eq, latticeNormSq_eq_sum]
    calc
      ∑ i : Fin d, (x i : ℝ) ^ 2 ≤ ∑ _i : Fin d, (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : |(x i : ℝ)| ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
          have h1 : |x i| ≤ ((2 ^ (k + 1) : ℕ) : ℤ) := (hhi_all i).le
          have h2 : |(x i : ℝ)| ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
            rw [← Int.cast_abs]
            exact_mod_cast h1
          push_cast at h2 ⊢
          linarith [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring]
        rw [← sq_abs (x i : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (d : ℝ) * (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (2 * Real.sqrt d * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
        calc
          (d : ℝ) * (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 =
              4 * (Real.sqrt d) ^ 2 * ((2 ^ k : ℕ) : ℝ) ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg d)]
            ring
          _ = (2 * Real.sqrt d * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by ring
  exact ⟨hlo, le_of_sq_le_sq hsq_hi (by positivity)⟩

private lemma infShell_disjoint {d k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (infShell d k₁) (infShell d k₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨hhi₁, i₁, hlo₁⟩ := mem_infShell_iff.mp hx₁
  obtain ⟨hhi₂, i₂, hlo₂⟩ := mem_infShell_iff.mp hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : ((2 ^ (k₁ + 1) : ℕ) : ℤ) ≤ ((2 ^ k₂ : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlt
    linarith [hhi₁ i₂, hlo₂]
  · have hpow : ((2 ^ (k₂ + 1) : ℕ) : ℤ) ≤ ((2 ^ k₁ : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hgt
    linarith [hhi₂ i₁, hlo₁]

private lemma exists_mem_infShell {d k₀ : ℕ} {x : Fin d → ℤ}
    (hx : ∃ i : Fin d, ((2 ^ k₀ : ℕ) : ℤ) ≤ |x i|) :
    ∃ k : ℕ, k₀ ≤ k ∧ x ∈ infShell d k := by
  classical
  rcases hx with ⟨i₀, hi₀⟩
  have hne : Nonempty (Fin d) := ⟨i₀⟩
  let M : ℕ := Finset.univ.sup fun i : Fin d ↦ (x i).natAbs
  have hM_ge : ∀ i : Fin d, (x i).natAbs ≤ M := fun i ↦
    Finset.le_sup (f := fun j : Fin d ↦ (x j).natAbs) (Finset.mem_univ i)
  have hex : ∃ n : ℕ, M < 2 ^ (n + 1) :=
    ⟨M, Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self M))⟩
  let k : ℕ := Nat.find hex
  have hk_hi : M < 2 ^ (k + 1) := Nat.find_spec hex
  have hk_lo : 2 ^ k ≤ M := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, pow_zero]
      have hpos : (1 : ℤ) ≤ ((2 ^ k₀ : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
      have h1 : 1 ≤ (x i₀).natAbs := by
        rw [← Int.ofNat_le, ← Int.abs_eq_natAbs]
        exact_mod_cast hpos.trans hi₀
      exact h1.trans (hM_ge i₀)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      have hnot := Nat.find_min hex (show m < k by omega)
      push Not at hnot
      rw [hm]
      exact hnot
  have hk₀_le : k₀ ≤ k := by
    have h1 : 2 ^ k₀ ≤ (x i₀).natAbs := by
      rw [← Int.ofNat_le, ← Int.abs_eq_natAbs]
      exact_mod_cast hi₀
    have h2 : 2 ^ k₀ ≤ M := h1.trans (hM_ge i₀)
    have hlt : 2 ^ k₀ < 2 ^ (k + 1) := lt_of_le_of_lt h2 hk_hi
    have hlt' : k₀ < k + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
    omega
  refine ⟨k, hk₀_le, mem_infShell_iff.mpr ⟨fun i ↦ ?_, ?_⟩⟩
  · have h1 : (|x i| : ℤ) ≤ (M : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hM_ge i
    have h2 : (M : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast hk_hi
    omega
  · obtain ⟨i₁, _, hi₁⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
      (fun i : Fin d ↦ (x i).natAbs)
    refine ⟨i₁, ?_⟩
    have h1 : (2 ^ k : ℤ) ≤ ((x i₁).natAbs : ℤ) := by
      rw [← hi₁]
      exact_mod_cast hk_lo
    rw [Int.abs_eq_natAbs]
    exact h1

private lemma tsum_le_centralBox_add_shells {d k₀ : ℕ} {g : (Fin d → ℤ) → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_sum : Summable g)
    {b : ℕ → ℝ} (hb_nonneg : ∀ k, 0 ≤ b k) (hb_sum : Summable b)
    (hb_bound : ∀ k, k₀ ≤ k → ∑ x ∈ infShell d k, g x ≤ b k) :
    ∑' x : Fin d → ℤ, g x ≤ (∑ x ∈ centralBox d k₀, g x) + ∑' m : ℕ, b (k₀ + m) := by
  classical
  have hb_shift : Summable (fun m : ℕ ↦ b (k₀ + m)) :=
    hb_sum.comp_injective (add_right_injective k₀)
  refine hg_sum.tsum_le_of_sum_le fun S ↦ ?_
  have hex_k : ∀ x : Fin d → ℤ, x ∉ centralBox d k₀ → ∃ k : ℕ, k₀ ≤ k ∧ x ∈ infShell d k := by
    intro x hx
    rw [mem_centralBox_iff] at hx
    push Not at hx
    exact exists_mem_infShell hx
  choose idx hidx_ge hidx_mem using hex_k
  let K : Finset ℕ := (S.filter fun x ↦ x ∉ centralBox d k₀).attach.image fun x ↦
    idx x.1 (by simpa using (Finset.mem_filter.mp x.2).2)
  let N : ℕ := K.sup (fun k ↦ k - k₀) + 1
  have hS_sub : S ⊆ centralBox d k₀ ∪ (Finset.Ico k₀ (k₀ + N)).biUnion (infShell d) := by
    intro x hxS
    rw [Finset.mem_union]
    by_cases hxB : x ∈ centralBox d k₀
    · exact Or.inl hxB
    · right
      rw [Finset.mem_biUnion]
      have hxF : x ∈ S.filter fun y ↦ y ∉ centralBox d k₀ := Finset.mem_filter.mpr ⟨hxS, hxB⟩
      have hk_mem : idx x hxB ∈ K := Finset.mem_image.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, rfl⟩
      have hk_sub : idx x hxB - k₀ ≤ K.sup (fun k ↦ k - k₀) :=
        Finset.le_sup (f := fun k ↦ k - k₀) hk_mem
      have hge := hidx_ge x hxB
      refine ⟨idx x hxB, Finset.mem_Ico.mpr ⟨hge, by omega⟩, hidx_mem x hxB⟩
  have hunion_le :
      ∑ x ∈ centralBox d k₀ ∪ (Finset.Ico k₀ (k₀ + N)).biUnion (infShell d), g x ≤
        (∑ x ∈ centralBox d k₀, g x) +
          ∑ x ∈ (Finset.Ico k₀ (k₀ + N)).biUnion (infShell d), g x := by
    have h := Finset.sum_union_inter
      (s₁ := centralBox d k₀) (s₂ := (Finset.Ico k₀ (k₀ + N)).biUnion (infShell d)) (f := g)
    have hinter_nn :
        0 ≤ ∑ x ∈ centralBox d k₀ ∩ (Finset.Ico k₀ (k₀ + N)).biUnion (infShell d), g x :=
      Finset.sum_nonneg fun _ _ ↦ hg_nonneg _
    linarith
  calc
    ∑ x ∈ S, g x ≤
        ∑ x ∈ centralBox d k₀ ∪ (Finset.Ico k₀ (k₀ + N)).biUnion (infShell d), g x :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ hg_nonneg _
    _ ≤ (∑ x ∈ centralBox d k₀, g x) +
          ∑ x ∈ (Finset.Ico k₀ (k₀ + N)).biUnion (infShell d), g x := hunion_le
    _ = (∑ x ∈ centralBox d k₀, g x) +
          ∑ k ∈ Finset.Ico k₀ (k₀ + N), ∑ x ∈ infShell d k, g x := by
      rw [Finset.sum_biUnion fun i _ j _ hij ↦ infShell_disjoint hij]
    _ ≤ (∑ x ∈ centralBox d k₀, g x) + ∑ k ∈ Finset.Ico k₀ (k₀ + N), b k := by
      refine add_le_add_right (Finset.sum_le_sum fun k hk ↦ ?_) _
      exact hb_bound k (Finset.mem_Ico.mp hk).1
    _ = (∑ x ∈ centralBox d k₀, g x) + ∑ m ∈ Finset.range N, b (k₀ + m) := by
      congr 1
      symm
      refine Finset.sum_nbij (fun m ↦ k₀ + m) (fun m hm ↦ ?_) (add_right_injective k₀).injOn
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hm
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · rw [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k - k₀, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    _ ≤ (∑ x ∈ centralBox d k₀, g x) + ∑' m : ℕ, b (k₀ + m) :=
      add_le_add_right (hb_shift.sum_le_tsum (Finset.range N) fun _ _ ↦ hb_nonneg _) _

end ShellDecomposition

/-! ### Heavy-tail rate envelope and small-frequency upper bound -/

section HeavyTailAsymptotics

private lemma exists_heavyTail_shell_bounds {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {α : ℝ} {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hA : IsLatticeRateMatrix A) (hHT : HasHeavyTail A α H) :
    ∃ (cLo cHi : ℝ) (R : ℕ), 0 < cLo ∧ 0 < cHi ∧ 1 ≤ R ∧
      ∀ x : Fin d → ℤ, (∃ i : Fin d, (R : ℤ) ≤ |x i|) →
        cLo * ‖latticeEuclidean x‖ ^ (-((d : ℝ) + α)) ≤ reducedRate A x ∧
          reducedRate A x ≤ cHi * ‖latticeEuclidean x‖ ^ (-((d : ℝ) + α)) := by
  classical
  rcases hHT with ⟨_, hHc, hHpos, _, hlim⟩
  have hd : 1 ≤ d := hA.one_le_dim
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩⟩
  obtain ⟨uMin, -, huMin⟩ :=
    IsCompact.exists_isMinOn isCompact_univ Set.univ_nonempty hHc.continuousOn
  obtain ⟨uMax, -, huMax⟩ :=
    IsCompact.exists_isMaxOn isCompact_univ Set.univ_nonempty hHc.continuousOn
  have hm_pos : 0 < H uMin := hHpos uMin
  have hM_pos : 0 < H uMax := hHpos uMax
  have hdist : ∀ᶠ x : Fin d → ℤ in Filter.cofinite,
      dist (if hx : x = 0 then 0 else
        reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) /
          H (latticeUnitSphere x hx)) 1 < 1 / 2 :=
    (Metric.tendsto_nhds.mp hlim) (1 / 2) (by norm_num)
  rw [Filter.eventually_cofinite] at hdist
  let bad : Set (Fin d → ℤ) :=
    {x : Fin d → ℤ | x = 0 ∨ ¬ (dist (if hx : x = 0 then 0 else
      reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) /
        H (latticeUnitSphere x hx)) 1 < 1 / 2)}
  have hbad_fin : bad.Finite := (Set.finite_singleton 0).union hdist
  let F : Finset (Fin d → ℤ) := hbad_fin.toFinset
  let R : ℕ := 1 + F.sup fun x ↦ Finset.univ.sup fun i : Fin d ↦ (x i).natAbs
  refine ⟨H uMin / 2, 3 * H uMax / 2, R, half_pos hm_pos, by positivity, by omega, fun x hxR ↦ ?_⟩
  have hx_not_bad : x ∉ bad := by
    intro hx_bad
    rcases hxR with ⟨i, hi⟩
    have hxF : x ∈ F := hbad_fin.mem_toFinset.mpr hx_bad
    have h1 : (x i).natAbs ≤ Finset.univ.sup fun j : Fin d ↦ (x j).natAbs :=
      Finset.le_sup (f := fun j : Fin d ↦ (x j).natAbs) (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j : Fin d ↦ (x j).natAbs) ≤
        F.sup fun y ↦ Finset.univ.sup fun j : Fin d ↦ (y j).natAbs :=
      Finset.le_sup (f := fun y ↦ Finset.univ.sup fun j : Fin d ↦ (y j).natAbs) hxF
    have hnat : (x i).natAbs < R := by omega
    rw [← Int.ofNat_lt, ← Int.abs_eq_natAbs] at hnat
    linarith
  have hxne : x ≠ 0 := fun hx0 ↦ hx_not_bad (Or.inl hx0)
  have hlt_half : dist (reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) /
      H (latticeUnitSphere x hxne)) 1 < 1 / 2 := by
    by_contra hnot
    exact hx_not_bad (Or.inr (by simpa [hxne] using hnot))
  rw [Real.dist_eq, abs_sub_lt_iff] at hlt_half
  have hH_pos : 0 < H (latticeUnitSphere x hxne) := hHpos _
  have hH_lo : H uMin ≤ H (latticeUnitSphere x hxne) := huMin (Set.mem_univ _)
  have hH_hi : H (latticeUnitSphere x hxne) ≤ H uMax := huMax (Set.mem_univ _)
  have hnorm_pos : 0 < ‖latticeEuclidean x‖ := latticeEuclidean_norm_pos hxne
  have hpow_pos : 0 < ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) :=
    Real.rpow_pos_of_pos hnorm_pos _
  have hdiv_lo : H uMin / 2 ≤ reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) := by
    have h1 : (1 / 2 : ℝ) * H (latticeUnitSphere x hxne) ≤
        reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) :=
      ((lt_div_iff₀ hH_pos).mp (by linarith [hlt_half.2])).le
    linarith
  have hdiv_hi : reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) ≤ 3 * H uMax / 2 := by
    have h1 : reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) ≤
        (3 / 2 : ℝ) * H (latticeUnitSphere x hxne) :=
      ((div_lt_iff₀ hH_pos).mp (by linarith [hlt_half.1])).le
    linarith
  refine ⟨?_, ?_⟩
  · calc
      (H uMin / 2) * ‖latticeEuclidean x‖ ^ (-((d : ℝ) + α)) =
          (H uMin / 2) / ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) := by
        rw [Real.rpow_neg hnorm_pos.le, ← div_eq_mul_inv]
      _ ≤ (reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α)) /
            ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) :=
        div_le_div_of_nonneg_right hdiv_lo hpow_pos.le
      _ = reducedRate A x := mul_div_cancel_right₀ _ hpow_pos.ne'
  · calc
      reducedRate A x = (reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α)) /
          ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) := (mul_div_cancel_right₀ _ hpow_pos.ne').symm
      _ ≤ (3 * H uMax / 2) / ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) :=
        div_le_div_of_nonneg_right hdiv_hi hpow_pos.le
      _ = (3 * H uMax / 2) * ‖latticeEuclidean x‖ ^ (-((d : ℝ) + α)) := by
        rw [Real.rpow_neg hnorm_pos.le, ← div_eq_mul_inv]

private lemma neg_fourierSymbol_eq_tsum {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (θ : Fin d → ℝ) :
    -fourierSymbol A θ =
      ∑' x : Fin d → ℤ, reducedRate A x * (1 - Real.cos (latticeInner x θ)) := by
  have hcos : Summable (fun x : Fin d → ℤ ↦ reducedRate A x * Real.cos (latticeInner x θ)) := by
    refine (summable_abs_reducedRate hA).of_norm_bounded fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hrate := summable_reducedRate hA
  have heq : (fun x : Fin d → ℤ ↦ reducedRate A x * (1 - Real.cos (latticeInner x θ))) =
      fun x ↦ reducedRate A x - reducedRate A x * Real.cos (latticeInner x θ) := by
    ext x; ring
  rw [fourierSymbol_eq_tsum_cos hA θ, heq, hrate.tsum_sub hcos, tsum_reducedRate_eq_zero hA,
    zero_sub]
  simp only [latticeInner_eq_sum]

private lemma summable_neg_fourierTerm {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (θ : Fin d → ℝ) :
    Summable (fun x : Fin d → ℤ ↦ reducedRate A x * (1 - Real.cos (latticeInner x θ))) := by
  refine ((summable_abs_reducedRate hA).mul_left 2).of_norm_bounded fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hcos : |1 - Real.cos (latticeInner x θ)| ≤ 2 := by
    have h1 := abs_le.mp (Real.abs_cos_le_one (latticeInner x θ))
    rw [abs_le]
    constructor <;> linarith
  calc
    |reducedRate A x| * |1 - Real.cos (latticeInner x θ)| ≤ |reducedRate A x| * 2 :=
      mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
    _ = 2 * |reducedRate A x| := mul_comm _ _

private lemma fourierSymbol_upper_of_hasHeavyTail {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {α : ℝ} {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hA : IsLatticeRateMatrix A) (hHT : HasHeavyTail A α H) :
    ∃ C > 0, ∀ θ : Fin d → ℝ, (∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) →
      -fourierSymbol A θ ≤ C * (∑ i : Fin d, θ i ^ 2) ^ (α / 2) := by
  classical
  have hd : 1 ≤ d := hA.one_le_dim
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hα : α ∈ Set.Ioo 0 2 := hHT.1
  obtain ⟨_, cHi, R, _, hcHi_pos, hR1, hrate_env⟩ := exists_heavyTail_shell_bounds hA hHT
  let k₀ : ℕ := R
  have hk₀_ge : R ≤ 2 ^ k₀ := Nat.le_of_lt Nat.lt_two_pow_self
  let C_bad : ℝ :=
    (∑ x ∈ centralBox d k₀, (1 / 2 : ℝ) * |reducedRate A x| * latticeNormSq x) *
      (Real.sqrt d * Real.pi) ^ (2 - α)
  have hC_bad_nonneg : 0 ≤ C_bad := by
    have hsum_nn : 0 ≤ ∑ x ∈ centralBox d k₀, (1 / 2 : ℝ) * |reducedRate A x| * latticeNormSq x :=
      Finset.sum_nonneg fun x _ ↦ by positivity [latticeNormSq_nonneg x]
    positivity
  let K₁ : ℝ := (4 : ℝ) ^ d * cHi * (2 * (d : ℝ))
  let K₂ : ℝ := (4 : ℝ) ^ d * cHi * 2
  let q₁ : ℝ := (2 : ℝ) ^ (2 - α)
  let q₂ : ℝ := (2 : ℝ) ^ (-α)
  have hq₁_gt1 : 1 < q₁ := Real.one_lt_rpow (by norm_num) (by linarith [hα.2])
  have hq₂_pos : 0 < q₂ := Real.rpow_pos_of_pos zero_lt_two _
  have hq₂_lt1 : q₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hα.1])
  let C : ℝ := C_bad + K₁ * (q₁ / (q₁ - 1)) + K₂ / (1 - q₂) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 < K₁ * (q₁ / (q₁ - 1)) := by
      have : 0 < q₁ - 1 := by linarith
      positivity
    have h2 : 0 < K₂ / (1 - q₂) := by
      have : 0 < 1 - q₂ := by linarith
      positivity
    linarith
  refine ⟨C, hC_pos, fun θ hθ ↦ ?_⟩
  by_cases hθ0 : θ = 0
  · subst hθ0
    have hα_half_ne : α / 2 ≠ 0 := by linarith [hα.1]
    simp [fourierSymbol_zero, Real.zero_rpow hα_half_ne]
  · have hsum_sq_pos : 0 < ∑ i : Fin d, θ i ^ 2 := by
      have hex : ∃ i : Fin d, θ i ≠ 0 := by
        by_contra h; push Not at h; exact hθ0 (funext h)
      rcases hex with ⟨i₀, hi₀⟩
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
    let r : ℝ := Real.sqrt (∑ i : Fin d, θ i ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_sq_pos
    have hr_sq : r ^ 2 = ∑ i : Fin d, θ i ^ 2 := Real.sq_sqrt hsum_sq_pos.le
    have hr_rpow_alpha : (∑ i : Fin d, θ i ^ 2) ^ (α / 2) = r ^ α := by
      rw [← hr_sq, ← Real.rpow_two r, ← Real.rpow_mul hr_pos.le]
      congr 1; ring
    have hr_le_pi : r ≤ Real.sqrt d * Real.pi := by
      have hsq : r ^ 2 ≤ (Real.sqrt d * Real.pi) ^ 2 := by
        rw [hr_sq, mul_pow, Real.sq_sqrt hd_pos.le]
        calc
          ∑ i : Fin d, θ i ^ 2 ≤ ∑ _i : Fin d, Real.pi ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have habs : |θ i| ≤ Real.pi := abs_le.mpr (hθ i)
            rw [← sq_abs (θ i)]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (d : ℝ) * Real.pi ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_sq_le_sq hsq (by positivity)
    let g : (Fin d → ℤ) → ℝ := fun x ↦ reducedRate A x * (1 - Real.cos (latticeInner x θ))
    have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by
      by_cases hx : x = 0
      · subst hx; simp [g]
      · exact mul_nonneg (reducedRate_nonneg_of_ne hA hx)
          (by linarith [Real.cos_le_one (latticeInner x θ)])
    have hg_sum : Summable g := summable_neg_fourierTerm hA θ
    have hbox_le : ∑ x ∈ centralBox d k₀, g x ≤ C_bad * r ^ α := by
      have h1 : ∑ x ∈ centralBox d k₀, g x ≤
          (∑ x ∈ centralBox d k₀, (1 / 2 : ℝ) * |reducedRate A x| * latticeNormSq x) * r ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hcos : 1 - Real.cos (latticeInner x θ) ≤ (latticeInner x θ) ^ 2 / 2 :=
          one_sub_cos_le_half_sq _
        have hcs : (latticeInner x θ) ^ 2 ≤ latticeNormSq x * r ^ 2 := by
          rw [latticeInner_eq_sum, latticeNormSq_eq_sum, hr_sq]
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ (x i : ℝ)) θ
        calc
          reducedRate A x * (1 - Real.cos (latticeInner x θ)) ≤
              |reducedRate A x| * ((latticeInner x θ) ^ 2 / 2) :=
            mul_le_mul (le_abs_self _) hcos (by linarith [Real.cos_le_one (latticeInner x θ)])
              (abs_nonneg _)
          _ ≤ |reducedRate A x| * (latticeNormSq x * r ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcs (by norm_num)) (abs_nonneg _)
          _ = (1 / 2 : ℝ) * |reducedRate A x| * latticeNormSq x * r ^ 2 := by ring
      have hr2 : r ^ 2 ≤ r ^ α * (Real.sqrt d * Real.pi) ^ (2 - α) := by
        have hsplit : r ^ 2 = r ^ α * r ^ (2 - α) := by
          rw [← Real.rpow_add hr_pos, add_sub_cancel, Real.rpow_two]
        rw [hsplit]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr_pos.le _)
        exact Real.rpow_le_rpow hr_pos.le hr_le_pi (by linarith [hα.2])
      calc
        ∑ x ∈ centralBox d k₀, g x ≤
            (∑ x ∈ centralBox d k₀, (1 / 2 : ℝ) * |reducedRate A x| * latticeNormSq x) * r ^ 2 :=
          h1
        _ ≤ (∑ x ∈ centralBox d k₀, (1 / 2 : ℝ) * |reducedRate A x| * latticeNormSq x) *
              (r ^ α * (Real.sqrt d * Real.pi) ^ (2 - α)) :=
          mul_le_mul_of_nonneg_left hr2
            (Finset.sum_nonneg fun x _ ↦ by positivity [latticeNormSq_nonneg x])
        _ = C_bad * r ^ α := by dsimp [C_bad]; ring
    let b₁ : ℕ → ℝ := fun k ↦ if (2 : ℝ) ^ k ≤ r⁻¹ then K₁ * r ^ 2 * q₁ ^ k else 0
    let b₂ : ℕ → ℝ := fun k ↦ if r⁻¹ < (2 : ℝ) ^ k then K₂ * q₂ ^ k else 0
    have hb₁_nonneg : ∀ k, 0 ≤ b₁ k := fun k ↦ by
      dsimp [b₁]; split_ifs <;> positivity
    have hb₂_nonneg : ∀ k, 0 ≤ b₂ k := fun k ↦ by
      dsimp [b₂]; split_ifs <;> positivity
    have hshell_bound : ∀ k, k₀ ≤ k → ∑ x ∈ infShell d k, g x ≤ b₁ k + b₂ k := by
      intro k hk
      have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      have hrate_k : ∀ x ∈ infShell d k,
          reducedRate A x ≤ cHi * ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) + α)) := by
        intro x hx
        obtain ⟨_, i₀, hi₀⟩ := mem_infShell_iff.mp hx
        have hR_le : (R : ℤ) ≤ |x i₀| := by
          have h1 : (R : ℤ) ≤ ((2 ^ k₀ : ℕ) : ℤ) := by exact_mod_cast hk₀_ge
          have h2 : ((2 ^ k₀ : ℕ) : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
          linarith
        have h1 := (hrate_env x ⟨i₀, hR_le⟩).2
        have hnorm_lo := (infShell_norm_bounds hx).1
        have hpow_le : ‖latticeEuclidean x‖ ^ (-((d : ℝ) + α)) ≤
            ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) + α)) :=
          Real.rpow_le_rpow_of_nonpos h2k_pos hnorm_lo (by linarith [hα.1])
        exact h1.trans (mul_le_mul_of_nonneg_left hpow_le hcHi_pos.le)
      by_cases hle_inv : (2 : ℝ) ^ k ≤ r⁻¹
      · have hquad : ∑ x ∈ infShell d k, g x ≤ K₁ * r ^ 2 * q₁ ^ k := by
          have hterm : ∀ x ∈ infShell d k,
              g x ≤ cHi * ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) + α)) *
                (2 * (d : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 2 * r ^ 2) := by
            intro x hx
            obtain ⟨_, i₀, hi₀⟩ := mem_infShell_iff.mp hx
            have hxne : x ≠ 0 := fun hx0 ↦ by
              subst hx0
              have : (1 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
              simp only [Pi.zero_apply, abs_zero] at hi₀; linarith
            have hcos : 1 - Real.cos (latticeInner x θ) ≤
                2 * (d : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 2 * r ^ 2 := by
              have h1 := one_sub_cos_le_half_sq (latticeInner x θ)
              have hcs : (latticeInner x θ) ^ 2 ≤ ‖latticeEuclidean x‖ ^ 2 * r ^ 2 := by
                rw [latticeInner_eq_sum, latticeEuclidean_norm_sq_eq, latticeNormSq_eq_sum, hr_sq]
                exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ (x i : ℝ)) θ
              have hnorm_hi := (infShell_norm_bounds hx).2
              have hnsq : ‖latticeEuclidean x‖ ^ 2 ≤
                  4 * (d : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 2 := by
                calc
                  ‖latticeEuclidean x‖ ^ 2 ≤ (2 * Real.sqrt d * ((2 ^ k : ℕ) : ℝ)) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) hnorm_hi 2
                  _ = 4 * (Real.sqrt d) ^ 2 * ((2 ^ k : ℕ) : ℝ) ^ 2 := by ring
                  _ = 4 * (d : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 2 := by
                    rw [Real.sq_sqrt hd_pos.le]
              nlinarith [sq_nonneg r]
            exact mul_le_mul (hrate_k x hx) hcos
              (by linarith [Real.cos_le_one (latticeInner x θ)]) (by positivity)
          calc
            ∑ x ∈ infShell d k, g x ≤
                ((infShell d k).card : ℝ) * (cHi * ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) + α)) *
                  (2 * (d : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 2 * r ^ 2)) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              exact Finset.sum_le_sum hterm
            _ ≤ ((4 : ℝ) ^ d * ((2 ^ k : ℕ) : ℝ) ^ (d : ℝ)) *
                  (cHi * ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) + α)) *
                    (2 * (d : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 2 * r ^ 2)) :=
              mul_le_mul_of_nonneg_right (infShell_card_le d k) (by positivity)
            _ = K₁ * r ^ 2 * q₁ ^ k := by
              dsimp [K₁, q₁]
              have hpow_comb : ((2 ^ k : ℕ) : ℝ) ^ (d : ℝ) *
                  ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) + α)) * ((2 ^ k : ℕ) : ℝ) ^ 2 =
                  ((2 : ℝ) ^ (2 - α)) ^ k := by
                rw [← Real.rpow_two ((2 ^ k : ℕ) : ℝ), ← Real.rpow_add h2k_pos,
                  ← Real.rpow_add h2k_pos]
                have hexp : (d : ℝ) + -((d : ℝ) + α) + 2 = 2 - α := by ring
                rw [hexp, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
                  ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (2 - α)) k,
                  ← Real.rpow_mul zero_le_two, mul_comm]
              calc
                (4 : ℝ) ^ d * ((2 ^ k : ℕ) : ℝ) ^ (d : ℝ) *
                    (cHi * ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) + α)) *
                      (2 * (d : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 2 * r ^ 2)) =
                    (4 : ℝ) ^ d * cHi * (2 * (d : ℝ)) * r ^ 2 *
                      (((2 ^ k : ℕ) : ℝ) ^ (d : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) + α)) *
                        ((2 ^ k : ℕ) : ℝ) ^ 2) := by ring
                _ = (4 : ℝ) ^ d * cHi * (2 * (d : ℝ)) * r ^ 2 * ((2 : ℝ) ^ (2 - α)) ^ k := by
                  rw [hpow_comb]
        simp only [b₁, b₂, hle_inv, ↓reduceIte, not_lt.mpr hle_inv, add_zero]
        exact hquad
      · have hgt_inv : r⁻¹ < (2 : ℝ) ^ k := lt_of_not_ge hle_inv
        have hunif : ∑ x ∈ infShell d k, g x ≤ K₂ * q₂ ^ k := by
          have hterm : ∀ x ∈ infShell d k,
              g x ≤ cHi * ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) + α)) * 2 := by
            intro x hx
            have hcos : 1 - Real.cos (latticeInner x θ) ≤ 2 := by
              linarith [Real.neg_one_le_cos (latticeInner x θ)]
            exact mul_le_mul (hrate_k x hx) hcos
              (by linarith [Real.cos_le_one (latticeInner x θ)]) (by positivity)
          calc
            ∑ x ∈ infShell d k, g x ≤
                ((infShell d k).card : ℝ) * (cHi * ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) + α)) * 2) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              exact Finset.sum_le_sum hterm
            _ ≤ ((4 : ℝ) ^ d * ((2 ^ k : ℕ) : ℝ) ^ (d : ℝ)) *
                  (cHi * ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) + α)) * 2) :=
              mul_le_mul_of_nonneg_right (infShell_card_le d k) (by positivity)
            _ = K₂ * q₂ ^ k := by
              dsimp [K₂, q₂]
              have hpow_comb : ((2 ^ k : ℕ) : ℝ) ^ (d : ℝ) *
                  ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) + α)) = ((2 : ℝ) ^ (-α)) ^ k := by
                rw [← Real.rpow_add h2k_pos]
                have hexp : (d : ℝ) + -((d : ℝ) + α) = -α := by ring
                rw [hexp, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
                  ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k,
                  ← Real.rpow_mul zero_le_two, mul_comm]
              calc
                (4 : ℝ) ^ d * ((2 ^ k : ℕ) : ℝ) ^ (d : ℝ) *
                    (cHi * ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) + α)) * 2) =
                    (4 : ℝ) ^ d * cHi * 2 *
                      (((2 ^ k : ℕ) : ℝ) ^ (d : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-((d : ℝ) + α))) := by
                  ring
                _ = (4 : ℝ) ^ d * cHi * 2 * ((2 : ℝ) ^ (-α)) ^ k := by rw [hpow_comb]
        simp only [b₁, b₂, hle_inv, hgt_inv, ↓reduceIte, zero_add]
        exact hunif
    have hex_N : ∃ n : ℕ, r⁻¹ < (2 : ℝ) ^ n := pow_unbounded_of_one_lt r⁻¹ (by norm_num)
    let N₀ : ℕ := Nat.find hex_N
    have hN₀_gt : r⁻¹ < (2 : ℝ) ^ N₀ := Nat.find_spec hex_N
    have hb₁_sum : Summable b₁ := by
      refine summable_of_ne_finset_zero (s := Finset.range N₀) fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      have hgt : r⁻¹ < (2 : ℝ) ^ k :=
        lt_of_lt_of_le hN₀_gt (pow_le_pow_right₀ (by norm_num) hk)
      simp [b₁, not_le.mpr hgt]
    have hb₂_sum : Summable b₂ := by
      refine ((summable_geometric_of_lt_one hq₂_pos.le hq₂_lt1).mul_left K₂).of_nonneg_of_le
        hb₂_nonneg fun k ↦ ?_
      dsimp [b₂]; split_ifs
      · exact le_rfl
      · positivity
    have hb₁_tsum : ∑' k : ℕ, b₁ k ≤ K₁ * (q₁ / (q₁ - 1)) * r ^ α := by
      rw [tsum_eq_sum (s := Finset.range N₀) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        have hgt : r⁻¹ < (2 : ℝ) ^ k :=
          lt_of_lt_of_le hN₀_gt (pow_le_pow_right₀ (by norm_num) hk)
        simp [b₁, not_le.mpr hgt]]
      rcases Nat.eq_zero_or_pos N₀ with hN0 | hNpos
      · rw [hN0, Finset.range_zero, Finset.sum_empty]
        have : 0 < q₁ - 1 := by linarith
        positivity [Real.rpow_pos_of_pos hr_pos α]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
        have hm_le : (2 : ℝ) ^ m ≤ r⁻¹ := by
          have hnot := Nat.find_min hex_N (show m < N₀ by omega)
          push Not at hnot
          exact hnot
        have hsum_le : ∑ k ∈ Finset.range (m + 1), b₁ k ≤
            ∑ k ∈ Finset.range (m + 1), K₁ * r ^ 2 * q₁ ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp [b₁]; split_ifs
          · exact le_rfl
          · positivity
        rw [hm]
        calc
          ∑ k ∈ Finset.range (m + 1), b₁ k ≤
              ∑ k ∈ Finset.range (m + 1), K₁ * r ^ 2 * q₁ ^ k := hsum_le
          _ = K₁ * r ^ 2 * ∑ k ∈ Finset.range (m + 1), q₁ ^ k := (Finset.mul_sum _ _ _).symm
          _ = K₁ * r ^ 2 * ((q₁ ^ (m + 1) - 1) / (q₁ - 1)) := by
            rw [geom_sum_eq hq₁_gt1.ne']
          _ ≤ K₁ * r ^ 2 * ((q₁ / (q₁ - 1)) * q₁ ^ m) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hq1_sub : 0 < q₁ - 1 := by linarith
            rw [div_mul_eq_mul_div]
            refine div_le_div_of_nonneg_right ?_ hq1_sub.le
            rw [pow_succ']
            linarith
          _ ≤ K₁ * r ^ 2 * ((q₁ / (q₁ - 1)) * (r⁻¹) ^ (2 - α)) := by
            have hq1_sub : 0 < q₁ - 1 := by linarith
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) hq1_sub.le))
              (by positivity)
            have hq1m : q₁ ^ m = ((2 : ℝ) ^ m) ^ (2 - α) := by
              dsimp [q₁]
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 - α)) m, ← Real.rpow_mul zero_le_two,
                ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two, mul_comm]
            rw [hq1m]
            exact Real.rpow_le_rpow (by positivity) hm_le (by linarith [hα.2])
          _ = K₁ * (q₁ / (q₁ - 1)) * r ^ α := by
            have hr_inv : (r⁻¹) ^ (2 - α) * r ^ 2 = r ^ α := by
              rw [← Real.rpow_neg_one r, ← Real.rpow_mul hr_pos.le, ← Real.rpow_two r,
                ← Real.rpow_add hr_pos]
              congr 1; ring
            calc
              K₁ * r ^ 2 * ((q₁ / (q₁ - 1)) * (r⁻¹) ^ (2 - α)) =
                  K₁ * (q₁ / (q₁ - 1)) * ((r⁻¹) ^ (2 - α) * r ^ 2) := by ring
              _ = K₁ * (q₁ / (q₁ - 1)) * r ^ α := by rw [hr_inv]
    have hb₂_tsum : ∑' k : ℕ, b₂ k ≤ (K₂ / (1 - q₂)) * r ^ α := by
      have hshift : (∑' k : ℕ, b₂ k) = ∑' j : ℕ, b₂ (N₀ + j) := by
        have h := Summable.sum_add_tsum_nat_add N₀ hb₂_sum
        have hzero : ∑ k ∈ Finset.range N₀, b₂ k = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hnot := Nat.find_min hex_N hk
          simp [b₂, hnot]
        rw [hzero, zero_add] at h
        simp_rw [add_comm N₀ _]
        exact h.symm
      rw [hshift]
      have hterm_eq : (fun j : ℕ ↦ b₂ (N₀ + j)) = fun j : ℕ ↦ K₂ * q₂ ^ N₀ * q₂ ^ j := by
        funext j
        have hgt : r⁻¹ < (2 : ℝ) ^ (N₀ + j) :=
          lt_of_lt_of_le hN₀_gt (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right N₀ j))
        simp only [b₂, hgt, ↓reduceIte]
        rw [pow_add]
        ring
      rw [hterm_eq, tsum_mul_left, tsum_geometric_of_lt_one hq₂_pos.le hq₂_lt1]
      have hq2N : q₂ ^ N₀ ≤ r ^ α := by
        have h1 : q₂ ^ N₀ = ((2 : ℝ) ^ N₀) ^ (-α) := by
          dsimp [q₂]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) N₀, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast (2 : ℝ) N₀, ← Real.rpow_mul zero_le_two, mul_comm]
        rw [h1]
        calc
          ((2 : ℝ) ^ N₀) ^ (-α) ≤ (r⁻¹) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hr_pos) hN₀_gt.le (by linarith [hα.1])
          _ = r ^ α := by
            rw [← Real.rpow_neg_one r, ← Real.rpow_mul hr_pos.le]
            congr 1; ring
      calc
        K₂ * q₂ ^ N₀ * (1 - q₂)⁻¹ ≤ K₂ * r ^ α * (1 - q₂)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2N (by positivity))
            (inv_nonneg.mpr (by linarith))
        _ = (K₂ / (1 - q₂)) * r ^ α := by rw [div_eq_mul_inv]; ring
    have htail_le : ∑' m : ℕ, (b₁ (k₀ + m) + b₂ (k₀ + m)) ≤
        (K₁ * (q₁ / (q₁ - 1)) + K₂ / (1 - q₂)) * r ^ α := by
      have hb_sum : Summable (fun k ↦ b₁ k + b₂ k) := hb₁_sum.add hb₂_sum
      have hshift_le : ∑' m : ℕ, (b₁ (k₀ + m) + b₂ (k₀ + m)) ≤ ∑' k : ℕ, (b₁ k + b₂ k) := by
        have h := Summable.sum_add_tsum_nat_add k₀ hb_sum
        have hnonneg_sum : 0 ≤ ∑ k ∈ Finset.range k₀, (b₁ k + b₂ k) :=
          Finset.sum_nonneg fun k _ ↦ add_nonneg (hb₁_nonneg k) (hb₂_nonneg k)
        simp_rw [add_comm k₀ _]
        linarith
      calc
        ∑' m : ℕ, (b₁ (k₀ + m) + b₂ (k₀ + m)) ≤ ∑' k : ℕ, (b₁ k + b₂ k) := hshift_le
        _ = (∑' k : ℕ, b₁ k) + ∑' k : ℕ, b₂ k := hb₁_sum.tsum_add hb₂_sum
        _ ≤ K₁ * (q₁ / (q₁ - 1)) * r ^ α + (K₂ / (1 - q₂)) * r ^ α := add_le_add hb₁_tsum hb₂_tsum
        _ = (K₁ * (q₁ / (q₁ - 1)) + K₂ / (1 - q₂)) * r ^ α := by ring
    calc
      -fourierSymbol A θ = ∑' x : Fin d → ℤ, g x := neg_fourierSymbol_eq_tsum hA θ
      _ ≤ (∑ x ∈ centralBox d k₀, g x) + ∑' m : ℕ, (b₁ (k₀ + m) + b₂ (k₀ + m)) :=
        tsum_le_centralBox_add_shells hg_nonneg hg_sum
          (fun k ↦ add_nonneg (hb₁_nonneg k) (hb₂_nonneg k)) (hb₁_sum.add hb₂_sum) hshell_bound
      _ ≤ C_bad * r ^ α + (K₁ * (q₁ / (q₁ - 1)) + K₂ / (1 - q₂)) * r ^ α :=
        add_le_add hbox_le htail_le
      _ ≤ C * r ^ α := by
        dsimp [C]
        nlinarith [Real.rpow_pos_of_pos hr_pos α]
      _ = C * (∑ i : Fin d, θ i ^ 2) ^ (α / 2) := by rw [hr_rpow_alpha]

end HeavyTailAsymptotics

/-! ### Small-frequency lower bound under regular heavy tails -/

section HeavyTailLowerBound

private lemma fourierSymbol_lower_of_hasHeavyTail {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {α : ℝ} {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hA : IsLatticeRateMatrix A) (hHT : HasHeavyTail A α H) :
    ∃ c > 0, ∀ θ : Fin d → ℝ, (∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) →
      c * (∑ i : Fin d, θ i ^ 2) ^ (α / 2) ≤ -fourierSymbol A θ := by
  classical
  have hd : 1 ≤ d := hA.one_le_dim
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hα : α ∈ Set.Ioo 0 2 := hHT.1
  obtain ⟨cLo, _, R, hcLo_pos, _, hR1, hrate_env⟩ := exists_heavyTail_shell_bounds hA hHT
  obtain ⟨cq, hcq_pos, hquad⟩ := exists_quad_lower_bound_fourierSymbol hA
  let δ : ℝ := Real.pi / (8 * Real.sqrt d * (R : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let c₁ : ℝ := cq * δ ^ (2 - α)
  let c₂ : ℝ := (cLo * (2 * Real.sqrt d) ^ (-((d : ℝ) + α)) / (32 * (d : ℝ))) *
    (Real.pi / (4 * Real.sqrt d)) ^ (-α)
  have hc₁_pos : 0 < c₁ := mul_pos hcq_pos (Real.rpow_pos_of_pos hδ_pos _)
  have hc₂_pos : 0 < c₂ := by positivity
  refine ⟨min c₁ c₂, lt_min hc₁_pos hc₂_pos, fun θ hθ ↦ ?_⟩
  by_cases hθ0 : θ = 0
  · subst hθ0
    have hα_half_ne : α / 2 ≠ 0 := by linarith [hα.1]
    simp [fourierSymbol_zero, Real.zero_rpow hα_half_ne]
  · have hsum_sq_pos : 0 < ∑ i : Fin d, θ i ^ 2 := by
      have hex : ∃ i : Fin d, θ i ≠ 0 := by
        by_contra h; push Not at h; exact hθ0 (funext h)
      rcases hex with ⟨i₀, hi₀⟩
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
    let r : ℝ := Real.sqrt (∑ i : Fin d, θ i ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_sq_pos
    have hr_sq : r ^ 2 = ∑ i : Fin d, θ i ^ 2 := Real.sq_sqrt hsum_sq_pos.le
    have hr_rpow_alpha : (∑ i : Fin d, θ i ^ 2) ^ (α / 2) = r ^ α := by
      rw [← hr_sq, ← Real.rpow_two r, ← Real.rpow_mul hr_pos.le]
      congr 1; ring
    by_cases hδ_le : δ ≤ r
    · calc
        min c₁ c₂ * (∑ i : Fin d, θ i ^ 2) ^ (α / 2) ≤ c₁ * r ^ α := by
          rw [hr_rpow_alpha]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hr_pos.le _)
        _ ≤ cq * r ^ 2 := by
          have hsplit : r ^ 2 = r ^ α * r ^ (2 - α) := by
            rw [← Real.rpow_add hr_pos, add_sub_cancel, Real.rpow_two]
          dsimp [c₁]
          rw [hsplit]
          calc
            cq * δ ^ (2 - α) * r ^ α = cq * (r ^ α * δ ^ (2 - α)) := by ring
            _ ≤ cq * (r ^ α * r ^ (2 - α)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hδ_pos.le hδ_le (by linarith [hα.2]))
                  (Real.rpow_nonneg hr_pos.le _))
                hcq_pos.le
        _ ≤ -fourierSymbol A θ := by
          rw [hr_sq]
          exact hquad θ hθ
    · have hr_lt_δ : r < δ := lt_of_not_ge hδ_le
      let M₀ : ℕ := Nat.floor (Real.pi / (4 * Real.sqrt d * r))
      have h2R_lt : (2 * R : ℝ) < Real.pi / (4 * Real.sqrt d * r) := by
        have h1 : Real.pi / (4 * Real.sqrt d * δ) = 2 * (R : ℝ) := by
          dsimp [δ]
          field_simp [Real.pi_pos.ne', hd_pos.ne', (show (R : ℝ) ≠ 0 by positivity)]
          ring
        rw [← h1]
        exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by gcongr)
      have h2R_le_M₀ : 2 * R ≤ M₀ := Nat.le_floor (by exact_mod_cast h2R_lt.le)
      have hM₀_pos : 0 < M₀ := by omega
      have hM₀_le : (M₀ : ℝ) ≤ Real.pi / (4 * Real.sqrt d * r) :=
        Nat.floor_le (by positivity)
      have hM₀_ge : Real.pi / (8 * Real.sqrt d * r) ≤ (M₀ : ℝ) := by
        have hlt := Nat.lt_floor_add_one (Real.pi / (4 * Real.sqrt d * r))
        have h1 : (M₀ : ℝ) + 1 ≤ 2 * (M₀ : ℝ) := by
          have : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_pos
          linarith
        have h2 : Real.pi / (4 * Real.sqrt d * r) ≤ 2 * (M₀ : ℝ) := by linarith
        have hhalf : Real.pi / (4 * Real.sqrt d * r) = 2 * (Real.pi / (8 * Real.sqrt d * r)) := by
          field_simp [Real.pi_pos.ne', hd_pos.ne', hr_pos.ne']
          ring
        linarith
      let s : Fin d → ℤ := fun i ↦ if 0 ≤ θ i then 1 else -1
      have hs_mul : ∀ i : Fin d, (s i : ℝ) * θ i = |θ i| := fun i ↦ by
        dsimp [s]
        split_ifs with h0
        · simp [abs_of_nonneg h0]
        · push Not at h0
          simp [abs_of_neg h0]
      let B : Finset (Fin d → ℤ) :=
        Fintype.piFinset fun i : Fin d ↦
          (Finset.Icc (M₀ : ℤ) (2 * (M₀ : ℤ))).image fun k : ℤ ↦ s i * k
      have hB_card : ((M₀ : ℝ) ^ d) ≤ (B.card : ℝ) := by
        have hcard : B.card = (M₀ + 1) ^ d := by
          simp only [B, Fintype.card_piFinset]
          have hfac : ∀ i : Fin d,
              ((Finset.Icc (M₀ : ℤ) (2 * (M₀ : ℤ))).image fun k : ℤ ↦ s i * k).card = M₀ + 1 := by
            intro i
            rw [Finset.card_image_of_injective]
            · rw [Int.card_Icc]
              omega
            · intro a b hab
              dsimp [s] at hab
              split_ifs at hab <;> omega
          simp only [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hcard, Nat.cast_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ M₀) d
      have hsum_abs_ge : r ≤ ∑ i : Fin d, |θ i| := by
        have hsq : r ^ 2 ≤ (∑ i : Fin d, |θ i|) ^ 2 := by
          rw [hr_sq]
          calc
            ∑ i : Fin d, θ i ^ 2 = ∑ i : Fin d, |θ i| ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
            _ ≤ (∑ i : Fin d, |θ i|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
        exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have hsum_abs_le : ∑ i : Fin d, |θ i| ≤ Real.sqrt d * r := by
        have hsq : (∑ i : Fin d, |θ i|) ^ 2 ≤ (Real.sqrt d * r) ^ 2 := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
            (fun i ↦ |θ i|)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, sq_abs] at hcs
          rw [mul_pow, Real.sq_sqrt hd_pos.le, hr_sq]
          exact hcs
        exact le_of_sq_le_sq hsq (by positivity)
      have hterm_box : ∀ x ∈ B,
          cLo * (2 * Real.sqrt d) ^ (-((d : ℝ) + α)) * (M₀ : ℝ) ^ (-((d : ℝ) + α)) *
            (1 / (32 * (d : ℝ))) ≤
          reducedRate A x * (1 - Real.cos (latticeInner x θ)) := by
        intro x hx
        have hcoord : ∀ i : Fin d, ∃ k : ℤ,
            (M₀ : ℤ) ≤ k ∧ k ≤ 2 * (M₀ : ℤ) ∧ x i = s i * k := by
          intro i
          rcases Finset.mem_image.mp (Fintype.mem_piFinset.mp hx i) with ⟨k, hk, hkx⟩
          obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
          exact ⟨k, hk1, hk2, hkx.symm⟩
        choose k hk1 hk2 hxk using hcoord
        have habs_xi : ∀ i : Fin d, |x i| = k i := fun i ↦ by
          rw [hxk i, abs_mul]
          have hs_abs : |s i| = 1 := by dsimp [s]; split_ifs <;> norm_num
          have hk_nn : (0 : ℤ) ≤ k i := (Nat.cast_nonneg M₀).trans (hk1 i)
          rw [hs_abs, one_mul, abs_of_nonneg hk_nn]
        have hx_R : (R : ℤ) ≤ |x ⟨0, hd⟩| := by
          rw [habs_xi ⟨0, hd⟩]
          have h1 : (R : ℤ) ≤ (M₀ : ℤ) := by exact_mod_cast (by omega : R ≤ M₀)
          exact h1.trans (hk1 ⟨0, hd⟩)
        have hnorm_hi : ‖latticeEuclidean x‖ ≤ 2 * Real.sqrt d * (M₀ : ℝ) := by
          have hsq : ‖latticeEuclidean x‖ ^ 2 ≤ (2 * Real.sqrt d * (M₀ : ℝ)) ^ 2 := by
            rw [latticeEuclidean_norm_sq_eq, latticeNormSq_eq_sum]
            calc
              ∑ i : Fin d, (x i : ℝ) ^ 2 ≤ ∑ _i : Fin d, (2 * (M₀ : ℝ)) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have h1 : |(x i : ℝ)| ≤ 2 * (M₀ : ℝ) := by
                  rw [← Int.cast_abs, habs_xi i]
                  exact_mod_cast hk2 i
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) h1 2
              _ = (d : ℝ) * (2 * (M₀ : ℝ)) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              _ = (2 * Real.sqrt d * (M₀ : ℝ)) ^ 2 := by
                calc
                  (d : ℝ) * (2 * (M₀ : ℝ)) ^ 2 =
                      4 * (Real.sqrt d) ^ 2 * (M₀ : ℝ) ^ 2 := by
                    rw [Real.sq_sqrt hd_pos.le]; ring
                  _ = (2 * Real.sqrt d * (M₀ : ℝ)) ^ 2 := by ring
          exact le_of_sq_le_sq hsq (by positivity)
        have hrate_x :
            cLo * (2 * Real.sqrt d) ^ (-((d : ℝ) + α)) * (M₀ : ℝ) ^ (-((d : ℝ) + α)) ≤
              reducedRate A x := by
          have h1 := (hrate_env x ⟨⟨0, hd⟩, hx_R⟩).1
          have hnorm_pos : 0 < ‖latticeEuclidean x‖ := by
            have h1' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
            have h2' : (R : ℝ) ≤ |(x ⟨0, hd⟩ : ℝ)| := by
              rw [← Int.cast_abs]; exact_mod_cast hx_R
            have hsq_pos : 0 < ‖latticeEuclidean x‖ ^ 2 := by
              rw [latticeEuclidean_norm_sq_eq, latticeNormSq_eq_sum]
              refine lt_of_lt_of_le ?_ (Finset.single_le_sum
                (f := fun i : Fin d ↦ (x i : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _)
                (Finset.mem_univ (⟨0, hd⟩ : Fin d)))
              exact sq_pos_of_ne_zero (abs_pos.mp (by linarith : (0 : ℝ) < |(x ⟨0, hd⟩ : ℝ)|))
            exact norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hsq_pos; norm_num at hsq_pos
          have hpow := Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm_hi
            (z := -((d : ℝ) + α)) (by linarith [hα.1, hd_pos])
          rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg M₀)] at hpow
          calc
            cLo * (2 * Real.sqrt d) ^ (-((d : ℝ) + α)) * (M₀ : ℝ) ^ (-((d : ℝ) + α)) =
                cLo * ((2 * Real.sqrt d) ^ (-((d : ℝ) + α)) * (M₀ : ℝ) ^ (-((d : ℝ) + α))) := by
              ring
            _ ≤ cLo * ‖latticeEuclidean x‖ ^ (-((d : ℝ) + α)) :=
              mul_le_mul_of_nonneg_left hpow hcLo_pos.le
            _ ≤ reducedRate A x := h1
        have hdot_eq : latticeInner x θ = ∑ i : Fin d, (k i : ℝ) * |θ i| := by
          rw [latticeInner_eq_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hxk i, Int.cast_mul, mul_comm (s i : ℝ), mul_assoc, hs_mul i, mul_comm]
        have hdot_lo : Real.pi / (8 * Real.sqrt d) ≤ latticeInner x θ := by
          rw [hdot_eq]
          calc
            Real.pi / (8 * Real.sqrt d) = (Real.pi / (8 * Real.sqrt d * r)) * r := by
              field_simp [Real.pi_pos.ne', hd_pos.ne', hr_pos.ne']
            _ ≤ (M₀ : ℝ) * (∑ i : Fin d, |θ i|) :=
              mul_le_mul hM₀_ge hsum_abs_ge hr_pos.le (Nat.cast_nonneg M₀)
            _ = ∑ i : Fin d, (M₀ : ℝ) * |θ i| := Finset.mul_sum _ _ _
            _ ≤ ∑ i : Fin d, (k i : ℝ) * |θ i| := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk1 i) (abs_nonneg _)
        have hdot_hi : latticeInner x θ ≤ Real.pi / 2 := by
          rw [hdot_eq]
          calc
            ∑ i : Fin d, (k i : ℝ) * |θ i| ≤ ∑ i : Fin d, (2 * (M₀ : ℝ)) * |θ i| := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk2 i) (abs_nonneg _)
            _ = 2 * (M₀ : ℝ) * (∑ i : Fin d, |θ i|) := (Finset.mul_sum _ _ _).symm
            _ ≤ 2 * (Real.pi / (4 * Real.sqrt d * r)) * (Real.sqrt d * r) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hM₀_le zero_le_two) hsum_abs_le
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
            _ = Real.pi / 2 := by
              field_simp [Real.pi_pos.ne', hd_pos.ne', hr_pos.ne']
              ring
        have hcos_lb : 1 / (32 * (d : ℝ)) ≤ 1 - Real.cos (latticeInner x θ) := by
          have h1 : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
          have hdot_pos : 0 < Real.pi / (8 * Real.sqrt d) := by positivity
          have hmem : latticeInner x θ ∈ Set.Icc (-Real.pi) Real.pi :=
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          have h2 := one_sub_cos_ge_distToTwoPiZ_sq (latticeInner x θ)
          rw [distToTwoPiZ_eq_abs_of_mem_Icc hmem, sq_abs] at h2
          calc
            1 / (32 * (d : ℝ)) = (2 / Real.pi ^ 2) * (Real.pi / (8 * Real.sqrt d)) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
              field_simp [Real.pi_pos.ne', hd_pos.ne']
              ring
            _ ≤ (2 / Real.pi ^ 2) * (latticeInner x θ) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hdot_lo 2) (by positivity)
            _ ≤ 1 - Real.cos (latticeInner x θ) := h2
        have hrate_nn : 0 ≤ reducedRate A x :=
          (by positivity : 0 ≤ cLo * (2 * Real.sqrt d) ^ (-((d : ℝ) + α)) *
            (M₀ : ℝ) ^ (-((d : ℝ) + α))).trans hrate_x
        exact mul_le_mul hrate_x hcos_lb (by positivity) hrate_nn
      have hsum_neg : Summable (fun x : Fin d → ℤ ↦
          reducedRate A x * (1 - Real.cos (latticeInner x θ))) :=
        summable_neg_fourierTerm hA θ
      have hfin_le : ∑ x ∈ B, reducedRate A x * (1 - Real.cos (latticeInner x θ)) ≤
          -fourierSymbol A θ := by
        rw [neg_fourierSymbol_eq_tsum hA θ]
        refine hsum_neg.sum_le_tsum B fun x _ ↦ ?_
        by_cases hx : x = 0
        · subst hx; simp
        · exact mul_nonneg (reducedRate_nonneg_of_ne hA hx)
            (by linarith [Real.cos_le_one (latticeInner x θ)])
      have hM_rpow : (Real.pi / (4 * Real.sqrt d)) ^ (-α) * r ^ α ≤ (M₀ : ℝ) ^ (-α) := by
        have hM₀_r_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
        calc
          (Real.pi / (4 * Real.sqrt d)) ^ (-α) * r ^ α =
              (Real.pi / (4 * Real.sqrt d) * r⁻¹) ^ (-α) := by
            rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hr_pos.le),
              ← Real.rpow_neg_one r, ← Real.rpow_mul hr_pos.le]
            congr 2; ring
          _ = (Real.pi / (4 * Real.sqrt d * r)) ^ (-α) := by
            congr 1; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
          _ ≤ (M₀ : ℝ) ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos hM₀_r_pos hM₀_le (by linarith [hα.1])
      calc
        min c₁ c₂ * (∑ i : Fin d, θ i ^ 2) ^ (α / 2) ≤ c₂ * r ^ α := by
          rw [hr_rpow_alpha]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hr_pos.le _)
        _ = (cLo * (2 * Real.sqrt d) ^ (-((d : ℝ) + α)) / (32 * (d : ℝ))) *
              ((Real.pi / (4 * Real.sqrt d)) ^ (-α) * r ^ α) := by
          dsimp [c₂]; ring
        _ ≤ (cLo * (2 * Real.sqrt d) ^ (-((d : ℝ) + α)) / (32 * (d : ℝ))) *
              (M₀ : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_left hM_rpow (by positivity)
        _ = ((M₀ : ℝ) ^ d) *
              (cLo * (2 * Real.sqrt d) ^ (-((d : ℝ) + α)) * (M₀ : ℝ) ^ (-((d : ℝ) + α)) *
                (1 / (32 * (d : ℝ)))) := by
          have hM₀_r_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
          have hpow_m : (M₀ : ℝ) ^ d * (M₀ : ℝ) ^ (-((d : ℝ) + α)) = (M₀ : ℝ) ^ (-α) := by
            rw [← Real.rpow_natCast (M₀ : ℝ) d, ← Real.rpow_add hM₀_r_pos]
            congr 1; ring
          calc
            (cLo * (2 * Real.sqrt d) ^ (-((d : ℝ) + α)) / (32 * (d : ℝ))) * (M₀ : ℝ) ^ (-α) =
                (cLo * (2 * Real.sqrt d) ^ (-((d : ℝ) + α)) * (1 / (32 * (d : ℝ)))) *
                  ((M₀ : ℝ) ^ d * (M₀ : ℝ) ^ (-((d : ℝ) + α))) := by
              rw [hpow_m]; ring
            _ = ((M₀ : ℝ) ^ d) *
                  (cLo * (2 * Real.sqrt d) ^ (-((d : ℝ) + α)) * (M₀ : ℝ) ^ (-((d : ℝ) + α)) *
                    (1 / (32 * (d : ℝ)))) := by ring
        _ ≤ (B.card : ℝ) *
              (cLo * (2 * Real.sqrt d) ^ (-((d : ℝ) + α)) * (M₀ : ℝ) ^ (-((d : ℝ) + α)) *
                (1 / (32 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_right hB_card (by positivity)
        _ ≤ ∑ x ∈ B, reducedRate A x * (1 - Real.cos (latticeInner x θ)) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum hterm_box
        _ ≤ -fourierSymbol A θ := hfin_le

end HeavyTailLowerBound

/-! ### Main theorem -/

section MainTheorem

/-- Two-sided `|θ|^α` bounds on `-ϕ_d(θ)` on `[-π, π]^d` under the regular heavy-tail
condition `HasHeavyTail A α H`. -/
theorem fourierSymbol_bounds_of_hasHeavyTail {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {α : ℝ} {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hA : IsLatticeRateMatrix A) (hHT : HasHeavyTail A α H) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ θ : Fin d → ℝ, (∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) →
      c * (∑ i : Fin d, θ i ^ 2) ^ (α / 2) ≤ -fourierSymbol A θ ∧
        -fourierSymbol A θ ≤ C * (∑ i : Fin d, θ i ^ 2) ^ (α / 2) := by
  obtain ⟨c, hc_pos, hlo⟩ := fourierSymbol_lower_of_hasHeavyTail hA hHT
  obtain ⟨C, hC_pos, hhi⟩ := fourierSymbol_upper_of_hasHeavyTail hA hHT
  exact ⟨c, C, hc_pos, hC_pos, fun θ hθ ↦ ⟨hlo θ hθ, hhi θ hθ⟩⟩

end MainTheorem

end Papers.arxiv_2610_27129
