module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Largest Circle Enclosing
   Exactly $n$ Interior Lattice Points. II", arXiv:2609.16081 (v1),
   https://arxiv.org/abs/2609.16081. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16081.Perturbation
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Main Theorems: Infinitude of $d$-MAC Numbers, Decoration Lower Bounds, and Volume Bounds

Formalizes the main structural theorems of the preprint:

- Constancy of $R_n^{(d)}$ across runs of non-$d$-MAC numbers following a $d$-MAC integer $k$
  (Lemma `\label{lem:main-d}`(b) and Lemma `\label{lem:main}`(b)) and the planar lattice-radius
  criterion $\rho_n < R_k \iff n \text{ is non-MAC}$ (Lemma `\label{lem:main}`(c)).
- Infinitude of $d$-MAC numbers for every $d \ge 2$ (Theorem `\label{thm:infinity-d-MAC}`),
  including the planar case of infinitely many MAC numbers (Theorems `\label{thm:1stA}` and
  `\label{thm:infinityMAC}`).
- Lower bound $D_n^{(d)} \ge 2 I_n^{(d)} + d + 1$ on the number of decorations of any strong
  $d$-MAC sphere (Theorem `\label{thm:DecorStrong-d-MAC}` and planar Theorem
  `\label{thm:DecorStrongMAC}`).
- Equivalence between the infinitude of non-$d$-MAC numbers and the infinitude of strong
  $d$-MAC numbers (Section 5.3 and Conjecture `\label{conj:DecorStrong-d-MAC}`(b)).
- Strict planar bounds $\sqrt{n/\pi} < R_n < \sqrt{2} + \sqrt{n/\pi}$ (Lemma `\label{lem:Rbound}`)
  and higher-dimensional bounds for $R_n^{(d)}$ (Theorem at line 657).

## Main declarations

- `isDMAC_zero`: $0$ is $d$-MAC with $R_0^{(d)} = \sqrt{d}/2$ for every $d \ge 2$.
- `lubor_eq_of_non_dmac_interval`, `lubor_eq_of_consecutive_dmac`: constancy of $R_n^{(d)}$ on
  non-$d$-MAC intervals.
- `maxLatticeRadius_two_lt_iff_not_isMAC`: planar criterion
  $\rho_n < R_k \iff \neg \text{IsMAC } n$.
- `setOf_isDMAC_infinite`, `setOf_isMAC_infinite`: infinitely many $d$-MAC and MAC numbers.
- `two_mul_impactingIndexNat_add_dim_add_one_le_card_decorations`,
  `two_mul_impactingIndexNat_add_three_le_card_decorations_two`: decoration lower bounds for
  strong $d$-MAC spheres.
- `infinitelyManyNonDMAC_iff_strongDMAC`, `nonMACInfinitelyMany_iff_strongMACInfinitelyMany`.
- `lubor_two_bounds`, `lubor_dim_bounds`, `lubor_dim_bounds_of_conjecture`.

## Source correspondence

- `arxiv2.tex` (`arXiv:2609.16081v1`):
  - Section 1, Theorem `\label{thm:1stA}`.
  - Section 3, Lemmas `\label{lem:main}`(b)-(c), and Theorem
    `\label{thm:infinityMAC}`.
  - Section 5, Theorem `\label{thm:DecorStrongMAC}` and Conjecture `\label{conj:StrongMAC}`.
  - Section 7, Lemma `\label{lem:main-d}`(b)-(c), Theorems `\label{thm:infinity-d-MAC}`, and the
    volume-radius theorem at line 657.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_16081

open Metric

/-- For every dimension `d ≥ 2`, `0` is `d`-MAC with `R_0^{(d)} = √d / 2`, attained at the
half-integer center `(1/2, ..., 1/2)`. -/
theorem isDMAC_zero {d : ℕ} (hd : 2 ≤ d) : IsDMAC d 0 ∧ lubor d 0 = √(d : ℝ) / 2 := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd1)
  let c₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  let r₀ : ℝ := √(d : ℝ) / 2
  have hr₀_pos : 0 < r₀ := half_pos hd_pos
  have hempty : interiorLatticePoints d c₀ r₀ = ∅ := by
    ext z
    simp only [mem_interiorLatticePoints, mem_ball, Finset.notMem_empty, iff_false, not_lt]
    rw [dist_eq_norm, ← Real.sqrt_sq hr₀_pos.le, ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hge_term : ∀ i : Fin d, (1 / 4 : ℝ) ≤ ‖(latticePoint d z - c₀) i‖ ^ 2 := by
      intro i
      simp only [PiLp.sub_apply, latticePoint_apply, Real.norm_eq_abs, sq_abs, c₀]
      have hcoord : (1 / 2 : ℝ) ≤ |(z i : ℝ) - 1 / 2| := by
        rcases le_or_gt (z i) 0 with hle | hgt
        · have : (z i : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
          rw [abs_of_nonpos (by linarith)]; linarith
        · have : (1 : ℝ) ≤ (z i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      have hsq_coord : (1 / 2 : ℝ) ^ 2 ≤ ((z i : ℝ) - 1 / 2) ^ 2 := by
        have hsq : |(1 / 2 : ℝ)| ^ 2 ≤ |(z i : ℝ) - 1 / 2| ^ 2 := by
          nlinarith [abs_nonneg ((z i : ℝ) - 1 / 2)]
        simpa [sq_abs] using hsq
      linarith
    calc r₀ ^ 2 = (d : ℝ) / 4 := by
          dsimp [r₀]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; norm_num
      _ = ∑ _i : Fin d, (1 / 4 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ i : Fin d, ‖(latticePoint d z - c₀) i‖ ^ 2 :=
          Finset.sum_le_sum (fun i _ ↦ hge_term i)
  have h0_encl : IsNEnclosing d 0 c₀ r₀ := ⟨hr₀_pos, by rw [hempty, Finset.card_empty]⟩
  have hle_r₀ : lubor d 0 ≤ r₀ := by
    refine csSup_le (enclosingRadii_nonempty hd1) ?_
    rintro r ⟨c, hr_pos, hcard0⟩
    rw [Finset.card_eq_zero] at hcard0
    let z : Fin d → ℤ := fun i ↦ ⌊c i + 1 / 2⌋
    have hz_not_in : z ∉ interiorLatticePoints d c r := by rw [hcard0]; simp
    rw [mem_interiorLatticePoints, mem_ball, not_lt] at hz_not_in
    have hdist_le : dist (latticePoint d z) c ≤ r₀ := by
      rw [dist_eq_norm, ← Real.sqrt_sq hr₀_pos.le, ← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [EuclideanSpace.norm_sq_eq]
      have hle_term : ∀ i : Fin d, ‖(latticePoint d z - c) i‖ ^ 2 ≤ (1 / 4 : ℝ) := by
        intro i
        simp only [PiLp.sub_apply, latticePoint_apply, Real.norm_eq_abs, sq_abs, z]
        have hlo : c i - 1 / 2 < (⌊c i + 1 / 2⌋ : ℝ) := by
          linarith [Int.lt_floor_add_one (c i + 1 / 2)]
        have hhi : (⌊c i + 1 / 2⌋ : ℝ) ≤ c i + 1 / 2 := Int.floor_le (c i + 1 / 2)
        nlinarith
      calc ∑ i : Fin d, ‖(latticePoint d z - c) i‖ ^ 2
          ≤ ∑ _i : Fin d, (1 / 4 : ℝ) := Finset.sum_le_sum (fun i _ ↦ hle_term i)
        _ = r₀ ^ 2 := by
            dsimp [r₀]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
            simp [div_eq_mul_inv]; norm_num
    exact le_trans hz_not_in hdist_le
  have hlub : lubor d 0 = r₀ :=
    le_antisymm hle_r₀ (le_csSup (enclosingRadii_bddAbove hd) ⟨c₀, h0_encl⟩)
  exact ⟨⟨c₀, hlub ▸ h0_encl⟩, hlub⟩

/-- Lemma (`\label{lem:main-d}`(b) and `\label{lem:main}`(b)): if `k` is `d`-MAC (`d ≥ 2`) and
every integer `j` with `k < j ≤ n` is non-`d`-MAC, then `R_n^{(d)} = R_k^{(d)}`. -/
theorem lubor_eq_of_non_dmac_interval {d k n : ℕ} (hd : 2 ≤ d)
    (hk : IsDMAC d k) (hkn : k < n)
    (hnon : ∀ j : ℕ, k < j → j ≤ n → ¬ IsDMAC d j) :
    lubor d n = lubor d k := by
  have hd1 : 1 ≤ d := by omega
  have hge : lubor d k ≤ lubor d n := lubor_monotone hd hkn.le
  refine le_antisymm ?_ hge
  by_contra hlt
  push Not at hlt
  obtain ⟨c_star, _, hm₀_lt, hn_le_sum, _⟩ :=
    exists_limit_lattice_sphere_of_not_isDMAC hd (hnon n hkn le_rfl)
  let m₀ := (interiorLatticePoints d c_star (lubor d n)).card
  by_cases hm₀_ge_k : k ≤ m₀
  · have hm₀_encl : IsNEnclosing d m₀ c_star (lubor d n) := ⟨lubor_pos hd, rfl⟩
    have hlub_m₀_ge : lubor d n ≤ lubor d m₀ :=
      le_csSup (enclosingRadii_bddAbove hd) ⟨c_star, hm₀_encl⟩
    have hlub_m₀_le : lubor d m₀ ≤ lubor d n := lubor_monotone hd hm₀_lt.le
    have hlub_m₀_eq : lubor d m₀ = lubor d n := le_antisymm hlub_m₀_le hlub_m₀_ge
    have hm₀_dmac : IsDMAC d m₀ := ⟨c_star, hlub_m₀_eq ▸ hm₀_encl⟩
    rcases eq_or_lt_of_le hm₀_ge_k with rfl | hk_lt_m₀
    · linarith
    · exact hnon m₀ hk_lt_m₀ hm₀_lt.le hm₀_dmac
  · push Not at hm₀_ge_k
    have hm_le : k - m₀ ≤ (decorations d c_star (lubor d n)).card := by omega
    obtain ⟨c', r', hr'_diff, hr'_encl⟩ :=
      exists_perturbed_sphere_with_exact_count hd1 c_star (lubor_pos hd) hm_le
        (half_pos (sub_pos.mpr hlt))
    have hcount_k : m₀ + (k - m₀) = k := Nat.add_sub_of_le hm₀_ge_k.le
    rw [hcount_k] at hr'_encl
    have hr'_le : r' ≤ lubor d k := le_csSup (enclosingRadii_bddAbove hd) ⟨c', hr'_encl⟩
    have hr'_gt : lubor d n - (lubor d n - lubor d k) / 2 < r' := by
      linarith [(abs_lt.mp hr'_diff).1]
    linarith

/-- Corollary (`\label{lem:main-d}`(b)): if `k < l` are consecutive `d`-MAC integers and `n`
satisfies `k < n < l`, then `R_n^{(d)} = R_k^{(d)}`. -/
theorem lubor_eq_of_consecutive_dmac {d k l n : ℕ} (hd : 2 ≤ d)
    (hk : IsDMAC d k) (hnon : ∀ j : ℕ, k < j → j < l → ¬ IsDMAC d j)
    (hkn : k < n) (hnl : n < l) :
    lubor d n = lubor d k :=
  lubor_eq_of_non_dmac_interval hd hk hkn (fun j hkj hjn ↦ hnon j hkj (lt_of_le_of_lt hjn hnl))

/-- If `n` is non-`d`-MAC, every `n`-enclosing sphere `(c, r)` has `r < R_n^{(d)}`. -/
theorem lt_lubor_of_not_isDMAC {d n : ℕ} (hd : 2 ≤ d) (hnot : ¬ IsDMAC d n)
    {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hc : IsNEnclosing d n c r) :
    r < lubor d n := by
  have hle : r ≤ lubor d n := le_csSup (enclosingRadii_bddAbove hd) ⟨c, hc⟩
  exact lt_of_le_of_ne hle (fun heq ↦ hnot ⟨c, heq ▸ hc⟩)

/-- Higher-dimensional Lemma (`\label{lem:main-d}`(c)): if `k < n`, `k` is `d`-MAC, all integers
strictly between `k` and `n` are non-`d`-MAC, and `r` is the radius of a largest lattice
`n`-enclosing sphere (`IsGreatest (latticeEnclosingRadii d n) r`), then
`r < R_k^{(d)} ↔ ¬ IsDMAC d n`. -/
theorem radius_lt_lubor_iff_not_isDMAC_of_isGreatest {d k n : ℕ} (hd : 2 ≤ d)
    (hk : IsDMAC d k) (hkn : k < n) (hnon : ∀ j : ℕ, k < j → j < n → ¬ IsDMAC d j)
    {r : ℝ} (hr : IsGreatest (latticeEnclosingRadii d n) r) :
    r < lubor d k ↔ ¬ IsDMAC d n := by
  constructor
  · intro hlt hdmac
    rcases hdmac with ⟨c, hc⟩
    have hlat : IsLatticeSphere d c (lubor d n) := isLatticeSphere_of_isDMAC hd hc
    have hmem : lubor d n ∈ latticeEnclosingRadii d n := ⟨c, hc, hlat⟩
    have hle_r : lubor d n ≤ r := hr.2 hmem
    have hmono : lubor d k ≤ lubor d n := lubor_monotone hd hkn.le
    linarith
  · intro hnot
    have hlub_eq : lubor d n = lubor d k :=
      lubor_eq_of_non_dmac_interval hd hk hkn (fun j hkj hjn ↦ by
        rcases eq_or_lt_of_le hjn with rfl | hlt
        · exact hnot
        · exact hnon j hkj hlt)
    rcases hr.1 with ⟨c, hc, _⟩
    rw [← hlub_eq]
    exact lt_lubor_of_not_isDMAC hd hnot hc

/-- Planar Lemma (`\label{lem:main}`(c)): if `k < n`, `k` is MAC, and all integers strictly
between `k` and `n` are non-MAC, then `ρ_n < R_k ↔ ¬ IsMAC n`. -/
theorem maxLatticeRadius_two_lt_iff_not_isMAC {k n : ℕ}
    (hk : IsMAC k) (hkn : k < n)
    (hnon : ∀ j : ℕ, k < j → j < n → ¬ IsMAC j) :
    maxLatticeRadius 2 n < lubor 2 k ↔ ¬ IsMAC n := by
  constructor
  · intro hlt hmac
    have heq := (isMAC_iff_maxLatticeRadius_eq_lubor n).mp hmac
    have hmono := lubor_monotone le_rfl hkn.le
    linarith
  · intro hnot
    have hlub_eq : lubor 2 n = lubor 2 k :=
      lubor_eq_of_non_dmac_interval le_rfl hk hkn (fun j hkj hjn ↦ by
        rcases eq_or_lt_of_le hjn with rfl | hlt
        · exact hnot
        · exact hnon j hkj hlt)
    rw [← hlub_eq]
    exact maxLatticeRadius_two_lt_lubor_of_not_isMAC hnot

/-- Theorem: for every dimension `d ≥ 2`, there are infinitely many
`d`-MAC numbers. -/
theorem setOf_isDMAC_infinite {d : ℕ} (hd : 2 ≤ d) :
    Set.Infinite {n : ℕ | IsDMAC d n} := by
  intro hfin
  let S : Finset ℕ := hfin.toFinset
  have h0_mem : 0 ∈ S := hfin.mem_toFinset.mpr (isDMAC_zero hd).1
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  let k : ℕ := S.max' hS_ne
  have hk_dmac : IsDMAC d k := hfin.mem_toFinset.mp (Finset.max'_mem S hS_ne)
  have hnon_after : ∀ j : ℕ, k < j → ¬ IsDMAC d j := by
    intro j hkj hj_dmac
    have hle := Finset.le_max' S j (hfin.mem_toFinset.mpr hj_dmac)
    omega
  have hconst : ∀ n : ℕ, k < n → lubor d n = lubor d k := fun n hkn ↦
    lubor_eq_of_non_dmac_interval hd hk_dmac hkn (fun j hkj _ ↦ hnon_after j hkj)
  have hgamma_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hpi_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlub_pos : 0 < lubor d k := lubor_pos hd
  let M : ℝ := ((lubor d k + 1) * √Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  let N : ℕ := max (k + 1) (⌈M⌉₊ + 1)
  have hk_lt_N : k < N := by dsimp [N]; omega
  have hM_lt_N : M < (N : ℝ) := by
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have h2 : (⌈M⌉₊ + 1 : ℕ) ≤ N := le_max_right _ _
    have h3 : ((⌈M⌉₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h2
    push_cast at h3
    linarith
  have hvol_bound := vol_le_lubor (n := N) hd
  rw [hconst N hk_lt_N] at hvol_bound
  have hpow_lt : ((lubor d k + 1) * √Real.pi) ^ d <
      (N : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1) := by
    dsimp [M] at hM_lt_N
    exact (div_lt_iff₀ hgamma_pos).mp hM_lt_N
  have hrpow_lt := Real.rpow_lt_rpow (pow_nonneg (by positivity) d) hpow_lt
    (one_div_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < d)))
  rw [← Real.rpow_natCast ((lubor d k + 1) * √Real.pi) d,
    ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at hrpow_lt
  have hlt_div : lubor d k + 1 <
      ((N : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi :=
    (lt_div_iff₀ hpi_pos).mpr hrpow_lt
  linarith

/-- Theorems (`\label{thm:1stA}` and `\label{thm:infinityMAC}`): there are infinitely many MAC
numbers. -/
theorem setOf_isMAC_infinite : Set.Infinite {n : ℕ | IsMAC n} :=
  setOf_isDMAC_infinite le_rfl

/-- Theorem: for every strong `d`-MAC number `n` (`d ≥ 2`) with
`d`-impacting index `I_n^{(d)}`, any `d`-MAC sphere `M_n^{(d)}` has at least `2 I_n^{(d)} + d + 1`
decorations. -/
theorem two_mul_impactingIndexNat_add_dim_add_one_le_card_decorations
    {d n : ℕ} (hd : 2 ≤ d) (hstrong : IsStrongDMAC d n)
    {c : EuclideanSpace ℝ (Fin d)} (hc : IsNEnclosing d n c (lubor d n)) :
    2 * impactingIndexNat d n + d + 1 ≤ (decorations d c (lubor d n)).card := by
  classical
  have hd1 : 1 ≤ d := by omega
  let I := impactingIndexNat d n
  let S_idx : Set ℕ := {k : ℕ | IsDMAC d (n + 1 + k)}
  have hS_ne : S_idx.Nonempty := by
    rcases (setOf_isDMAC_infinite hd).exists_gt (n + 1) with ⟨m, hm_dmac, hm_gt⟩
    refine ⟨m - (n + 1), ?_⟩
    have heq : n + 1 + (m - (n + 1)) = m := Nat.add_sub_of_le hm_gt.le
    simpa [S_idx, heq] using hm_dmac
  have hnon_run : ∀ j : ℕ, j < I → ¬ IsDMAC d (n + 1 + j) := fun j hj hmem ↦
    not_lt_of_ge (Nat.sInf_le hmem) hj
  have hI_pos : 1 ≤ I := by
    by_contra h0
    push Not at h0
    have hI0 : I = 0 := by omega
    have hmem0 : 0 ∈ S_idx := by
      rw [← hI0]; exact Nat.sInf_mem hS_ne
    simpa [S_idx] using hstrong.2 hmem0
  have hnon_interval : ∀ m : ℕ, n < m → m ≤ n + I → ¬ IsDMAC d m := by
    intro m hnm hmI
    have heq : m = n + 1 + (m - (n + 1)) := by omega
    rw [heq]
    exact hnon_run (m - (n + 1)) (by omega)
  have hlub_eq : ∀ m : ℕ, n < m → m ≤ n + I → lubor d m = lubor d n := fun m hnm hmI ↦
    lubor_eq_of_non_dmac_interval hd hstrong.1 hnm
      (fun j hnj hjm ↦ hnon_interval j hnj (hjm.trans hmI))
  by_contra hle
  push Not at hle
  let r := lubor d n
  have hr_pos : 0 < r := hc.1
  let D := decorations d c r
  have hlat := isLatticeSphere_of_isDMAC hd hc
  have hD_ge : d + 1 ≤ D.card := hlat.2
  obtain ⟨F, hF_sub, hF_card⟩ :=
    Finset.exists_subset_card_eq (n := d - 1) (by omega : d - 1 ≤ D.card)
  let S_vec : Finset (EuclideanSpace ℝ (Fin d)) := F.image (fun z ↦ latticePoint d z - c)
  have hSvec_card : S_vec.card < d := by
    have h1 : S_vec.card ≤ F.card := Finset.card_image_le
    omega
  obtain ⟨u, hu_norm, hu_orth⟩ := exists_unit_orthogonal_of_card_lt S_vec hSvec_card
  let D_rest := D \ F
  have hDrest_card : D_rest.card ≤ 2 * I + 1 := by
    rw [Finset.card_sdiff_of_subset hF_sub]
    change D.card < 2 * I + d + 1 at hle
    omega
  let D_pos := D_rest.filter (fun z ↦ 0 < inner ℝ (latticePoint d z - c) u)
  let D_neg := D_rest.filter (fun z ↦ 0 < inner ℝ (latticePoint d z - c) (-u))
  have hdisj_pn : Disjoint D_pos D_neg := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := (Finset.mem_filter.mp hz1).2
    have h2 := (Finset.mem_filter.mp hz2).2
    rw [inner_neg_right] at h2
    linarith
  have hunion_sub : D_pos ∪ D_neg ⊆ D_rest :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_le : D_pos.card + D_neg.card ≤ 2 * I + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_pn]
    exact le_trans (Finset.card_le_card hunion_sub) hDrest_card
  let v : EuclideanSpace ℝ (Fin d) := if D_pos.card ≤ I then u else -u
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]; split_ifs <;> [skip; rw [norm_neg]] <;> exact hu_norm
  have hv_orth_F : ∀ z ∈ F, inner ℝ (latticePoint d z - c) v = 0 := by
    intro z hz
    have h0 : inner ℝ (latticePoint d z - c) u = 0 :=
      hu_orth _ (Finset.mem_image_of_mem _ hz)
    dsimp [v]; split_ifs
    · exact h0
    · rw [inner_neg_right, h0, neg_zero]
  let D_in := D.filter (fun z ↦ 0 < inner ℝ (latticePoint d z - c) v)
  have hDin_eq : D_in = if D_pos.card ≤ I then D_pos else D_neg := by
    ext z
    by_cases hcond : D_pos.card ≤ I
    · simp only [D_in, D_pos, D_neg, D_rest, hcond, ↓reduceIte, v, Finset.mem_filter,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨hzD, hpos⟩
        refine ⟨⟨hzD, fun hzF ↦ ?_⟩, hpos⟩
        have := hv_orth_F z hzF
        simp [v, hcond] at this
        linarith
      · rintro ⟨⟨hzD, _⟩, hpos⟩; exact ⟨hzD, hpos⟩
    · simp only [D_in, D_pos, D_neg, D_rest, hcond, ↓reduceIte, v, Finset.mem_filter,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨hzD, hpos⟩
        refine ⟨⟨hzD, fun hzF ↦ ?_⟩, hpos⟩
        have := hv_orth_F z hzF
        simp [v, hcond] at this
        rw [inner_neg_right] at hpos
        linarith
      · rintro ⟨⟨hzD, _⟩, hpos⟩; exact ⟨hzD, hpos⟩
  have hDin_le_I : D_in.card ≤ I := by
    rw [hDin_eq]
    split_ifs with hcond
    · exact hcond
    · omega
  let InSet := interiorLatticePoints d c r
  let OutSet := (latticeBox d c (r + 2)).filter (fun z ↦ r < dist (latticePoint d z) c)
  let δ₁ : ℝ := if hne : InSet.Nonempty then
    min (1 / 2) ((InSet.inf' hne (fun z ↦ r - dist (latticePoint d z) c)) / 2)
  else 1 / 2
  let δ₂ : ℝ := if hne : OutSet.Nonempty then
    min (1 / 2) ((OutSet.inf' hne (fun z ↦ dist (latticePoint d z) c - r)) / 3)
  else 1 / 2
  let δ₃ : ℝ := if hne : D_in.Nonempty then
    min (1 / 2) (D_in.inf' hne (fun z ↦ inner ℝ (latticePoint d z - c) v))
  else 1 / 2
  have hδ₁_pos : 0 < δ₁ := by
    dsimp [δ₁]; split_ifs with hne
    · refine lt_min (by norm_num) (half_pos ?_)
      rw [Finset.lt_inf'_iff]; intro z hz
      exact sub_pos.mpr (mem_ball.mp (mem_interiorLatticePoints.mp hz))
    · norm_num
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with hne
    · refine lt_min (by norm_num) (div_pos ?_ (by norm_num))
      rw [Finset.lt_inf'_iff]; intro z hz
      exact sub_pos.mpr (Finset.mem_filter.mp hz).2
    · norm_num
  have hδ₃_pos : 0 < δ₃ := by
    dsimp [δ₃]; split_ifs with hne
    · refine lt_min (by norm_num) ?_
      rw [Finset.lt_inf'_iff]; intro z hz
      exact (Finset.mem_filter.mp hz).2
    · norm_num
  let s : ℝ := min (min δ₁ δ₂) δ₃
  have hs_pos : 0 < s := lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos
  have hs_le_half : s ≤ 1 / 2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by
    dsimp [δ₁]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]))
  let c' : EuclideanSpace ℝ (Fin d) := c + s • v
  have hsame : interiorLatticePoints d c' r = InSet ∪ D_in := by
    ext z
    simp only [mem_interiorLatticePoints, mem_ball, Finset.mem_union, Finset.mem_filter,
      mem_decorations, mem_sphere, InSet, D_in, D]
    by_cases hdist_eq : dist (latticePoint d z) c = r
    · simp only [hdist_eq, lt_irrefl, true_and, false_or]
      have hsq_iff : dist (latticePoint d z) c' < r ↔ dist (latticePoint d z) c' ^ 2 < r ^ 2 := by
        constructor
        · intro hlt
          exact sq_lt_sq.mpr (by rw [abs_of_nonneg dist_nonneg, abs_of_pos hr_pos]; exact hlt)
        · intro hsq; nlinarith [dist_nonneg (x := latticePoint d z) (y := c')]
      rw [hsq_iff, dist_eq_norm]
      have hsub : latticePoint d z - c' = (latticePoint d z - c) - s • v := by dsimp [c']; abel
      rw [hsub, norm_sub_sq_real, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg hs_pos.le,
        ← dist_eq_norm, hdist_eq, inner_smul_right]
      constructor
      · intro hlt
        have hpos_in : 0 < 2 * (s * inner ℝ (latticePoint d z - c) v) := by nlinarith
        exact pos_of_mul_pos_right (pos_of_mul_pos_right hpos_in (by positivity)) hs_pos.le
      · intro hpos_in
        have hmem_Din : z ∈ D_in := Finset.mem_filter.mpr
          ⟨mem_decorations.mpr (mem_sphere.mpr hdist_eq), hpos_in⟩
        have hne : D_in.Nonempty := ⟨z, hmem_Din⟩
        have hs_le_δ₃ : s ≤ δ₃ := min_le_right _ _
        have hδ₃_le : δ₃ ≤ D_in.inf' hne (fun w ↦ inner ℝ (latticePoint d w - c) v) := by
          dsimp [δ₃]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
        have hinf_le : D_in.inf' hne (fun w ↦ inner ℝ (latticePoint d w - c) v) ≤
            inner ℝ (latticePoint d z - c) v := Finset.inf'_le _ hmem_Din
        nlinarith
    · simp only [hdist_eq, false_and, or_false]
      have hcc' : dist c c' = s := by
        dsimp [c']
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hv_norm, mul_one,
          Real.norm_of_nonneg hs_pos.le]
      constructor
      · intro hlt
        by_contra hge
        push Not at hge
        have hgt : r < dist (latticePoint d z) c := lt_of_le_of_ne hge (Ne.symm hdist_eq)
        have htri : dist (latticePoint d z) c ≤ dist (latticePoint d z) c' + dist c' c :=
          dist_triangle _ _ _
        rw [dist_comm c' c, hcc'] at htri
        by_cases hz_box : z ∈ latticeBox d c (r + 2)
        · have hz_out : z ∈ OutSet := Finset.mem_filter.mpr ⟨hz_box, hgt⟩
          have hne : OutSet.Nonempty := ⟨z, hz_out⟩
          have hs_le_δ₂ : s ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
          have hδ₂_le : δ₂ ≤ (OutSet.inf' hne (fun w ↦ dist (latticePoint d w) c - r)) / 3 := by
            dsimp [δ₂]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
          have hinf_le : OutSet.inf' hne (fun w ↦ dist (latticePoint d w) c - r) ≤
              dist (latticePoint d z) c - r := Finset.inf'_le _ hz_out
          linarith
        · have hgt_r2 : r + 2 ≤ dist (latticePoint d z) c := by
            by_contra hlt2
            push Not at hlt2
            exact hz_box (Fintype.mem_piFinset.mpr (fun i ↦
              latticePoint_mem_ball_coord_bounds (mem_ball.mpr hlt2) i))
          linarith
      · intro hlt
        have hne : InSet.Nonempty := ⟨z, mem_interiorLatticePoints.mpr (mem_ball.mpr hlt)⟩
        have hs_le_δ₁ : s ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
        have hδ₁_le : δ₁ ≤ (InSet.inf' hne (fun w ↦ r - dist (latticePoint d w) c)) / 2 := by
          dsimp [δ₁]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
        have hinf_le : InSet.inf' hne (fun w ↦ r - dist (latticePoint d w) c) ≤
            r - dist (latticePoint d z) c :=
          Finset.inf'_le _ (mem_interiorLatticePoints.mpr (mem_ball.mpr hlt))
        have htri : dist (latticePoint d z) c' ≤ dist (latticePoint d z) c + dist c c' :=
          dist_triangle _ _ _
        linarith
  have hcard_c' : (interiorLatticePoints d c' r).card = n + D_in.card := by
    rw [hsame, Finset.card_union_of_disjoint, hc.2]
    exact Disjoint.mono_right (Finset.filter_subset _ _)
      (disjoint_interiorLatticePoints_decorations d c r)
  by_cases hDin0 : D_in.card = 0
  · have hc'_encl : IsNEnclosing d n c' (lubor d n) := ⟨hr_pos, by dsimp [r] at hcard_c'; omega⟩
    have hc'_lat := isLatticeSphere_of_isDMAC hd hc'_encl
    have hdec_c'_empty : (decorations d c' r).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [mem_decorations, mem_sphere, dist_eq_norm] at hz
      have hsq : ‖latticePoint d z - c'‖ ^ 2 = r ^ 2 := by rw [hz]
      have hsub : latticePoint d z - c' = (latticePoint d z - c) - s • v := by dsimp [c']; abel
      rw [hsub, norm_sub_sq_real, norm_smul, hv_norm, mul_one,
        Real.norm_of_nonneg hs_pos.le] at hsq
      have htri1 : dist (latticePoint d z) c ≤ dist (latticePoint d z) c' + dist c' c :=
        dist_triangle _ _ _
      have htri2 : dist (latticePoint d z) c' ≤ dist (latticePoint d z) c + dist c c' :=
        dist_triangle _ _ _
      have hcc' : dist c c' = s := by
        dsimp [c']; rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hv_norm, mul_one,
          Real.norm_of_nonneg hs_pos.le]
      have hdist_z' : dist (latticePoint d z) c' = r := by rw [dist_eq_norm, hz]
      rw [dist_comm c' c, hcc', hdist_z'] at htri1
      rw [hcc', hdist_z'] at htri2
      by_cases hlt_r : dist (latticePoint d z) c < r
      · have hne : InSet.Nonempty := ⟨z, mem_interiorLatticePoints.mpr (mem_ball.mpr hlt_r)⟩
        have hs_le_δ₁ : s ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
        have hδ₁_le : δ₁ ≤ (InSet.inf' hne (fun w ↦ r - dist (latticePoint d w) c)) / 2 := by
          dsimp [δ₁]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
        have hinf_le : InSet.inf' hne (fun w ↦ r - dist (latticePoint d w) c) ≤
            r - dist (latticePoint d z) c :=
          Finset.inf'_le _ (mem_interiorLatticePoints.mpr (mem_ball.mpr hlt_r))
        linarith
      · push Not at hlt_r
        rcases eq_or_lt_of_le hlt_r with heq_r | hgt_r
        · have hdist_r : dist (latticePoint d z) c = r := heq_r.symm
          rw [dist_eq_norm] at heq_r
          rw [heq_r, inner_smul_right] at hsq
          have hpos_in : 0 < inner ℝ (latticePoint d z - c) v := by nlinarith
          have hz_in_Din : z ∈ D_in := Finset.mem_filter.mpr
            ⟨mem_decorations.mpr (mem_sphere.mpr hdist_r), hpos_in⟩
          rw [Finset.card_eq_zero.mp hDin0] at hz_in_Din
          simp at hz_in_Din
        · by_cases hz_box : z ∈ latticeBox d c (r + 2)
          · have hz_out : z ∈ OutSet := Finset.mem_filter.mpr ⟨hz_box, hgt_r⟩
            have hne : OutSet.Nonempty := ⟨z, hz_out⟩
            have hs_le_δ₂ : s ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
            have hδ₂_le : δ₂ ≤ (OutSet.inf' hne (fun w ↦ dist (latticePoint d w) c - r)) / 3 := by
              dsimp [δ₂]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
            have hinf_le : OutSet.inf' hne (fun w ↦ dist (latticePoint d w) c - r) ≤
                dist (latticePoint d z) c - r := Finset.inf'_le _ hz_out
            linarith
          · have hgt_r2 : r + 2 ≤ dist (latticePoint d z) c := by
              by_contra hlt2; push Not at hlt2
              exact hz_box (Fintype.mem_piFinset.mpr (fun i ↦
                latticePoint_mem_ball_coord_bounds (mem_ball.mpr hlt2) i))
            linarith
    have := hc'_lat.2
    dsimp [r] at hdec_c'_empty
    omega
  · have hDin_pos : 1 ≤ D_in.card := Nat.one_le_iff_ne_zero.mpr hDin0
    let m := n + D_in.card
    have hnm : n < m := by omega
    have hmI : m ≤ n + I := by omega
    have hlub_m : lubor d m = r := hlub_eq m hnm hmI
    exact hnon_interval m hnm hmI ⟨c', hlub_m ▸ ⟨hr_pos, hcard_c'⟩⟩

/-- Planar Theorem: for every strong MAC number `n` with impacting
index `I_n`, any MAC circle `M_n` has at least `2 I_n + 3` decorations. -/
theorem two_mul_impactingIndexNat_add_three_le_card_decorations_two
    {n : ℕ} (hstrong : IsStrongMAC n)
    {c : EuclideanSpace ℝ (Fin 2)} (hc : IsNEnclosing 2 n c (lubor 2 n)) :
    2 * impactingIndexNat 2 n + 3 ≤ (decorations 2 c (lubor 2 n)).card := by
  have h := two_mul_impactingIndexNat_add_dim_add_one_le_card_decorations le_rfl hstrong hc
  omega

/-- Equivalence in Conjecture(b): for every `d ≥ 2`, there are
infinitely many non-`d`-MAC numbers iff there are infinitely many strong `d`-MAC numbers. -/
theorem infinitelyManyNonDMAC_iff_strongDMAC {d : ℕ} (hd : 2 ≤ d) :
    InfinitelyManyNonDMACConjecture d ↔
      Set.Infinite {n : ℕ | IsStrongDMAC d n} := by
  constructor
  · intro hnon_inf hstrong_fin
    let S : Finset ℕ := hstrong_fin.toFinset
    let N₀ : ℕ := if hne : S.Nonempty then S.max' hne + 1 else 0
    obtain ⟨m, hm_dmac, hm_ge⟩ := (setOf_isDMAC_infinite hd).exists_gt N₀
    have hall_dmac : ∀ k : ℕ, IsDMAC d (m + k) := by
      intro k
      induction k with
      | zero => simpa using hm_dmac
      | succ k ih =>
        by_contra hnot
        have hstr : IsStrongDMAC d (m + k) := ⟨ih, by simpa [Nat.add_assoc] using hnot⟩
        have hmem : m + k ∈ S := hstrong_fin.mem_toFinset.mpr hstr
        have hne : S.Nonempty := ⟨m + k, hmem⟩
        have hle := Finset.le_max' S (m + k) hmem
        have hN₀_eq : N₀ = S.max' hne + 1 := by dsimp [N₀]; simp [hne]
        omega
    have hsub : {n : ℕ | ¬ IsDMAC d n} ⊆ (Finset.range m : Set ℕ) := by
      intro n hn
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      push Not at hge
      have heq : n = m + (n - m) := (Nat.add_sub_of_le hge).symm
      rw [heq] at hn
      exact hn (hall_dmac (n - m))
    exact hnon_inf ((Finset.finite_toSet _).subset hsub)
  · intro hstrong_inf
    refine hstrong_inf.image (f := (· + 1)) ?_ |>.mono ?_
    · intro a _ b _ hab; dsimp only at hab; omega
    · rintro _ ⟨n, hn, rfl⟩
      exact hn.2

/-- Planar equivalence (Section 5.3): Conjecture is equivalent to
Conjecture. -/
theorem nonMACInfinitelyMany_iff_strongMACInfinitelyMany :
    NonMACInfinitelyManyConjecture ↔ StrongMACInfinitelyManyConjecture :=
  infinitelyManyNonDMAC_iff_strongDMAC le_rfl

/-- Any circle in `ℝ^2` passing through three distinct integer lattice points has rational
squared radius. -/
lemma rational_sq_radius_of_three_lattice_points
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {z₁ z₂ z₃ : Fin 2 → ℤ} (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃)
    (hz₁ : latticePoint 2 z₁ ∈ sphere c r)
    (hz₂ : latticePoint 2 z₂ ∈ sphere c r)
    (hz₃ : latticePoint 2 z₃ ∈ sphere c r) :
    ∃ q : ℚ, r ^ 2 = (q : ℝ) := by
  let x₁ : ℚ := z₁ 0; let y₁ : ℚ := z₁ 1
  let x₂ : ℚ := z₂ 0; let y₂ : ℚ := z₂ 1
  let x₃ : ℚ := z₃ 0; let y₃ : ℚ := z₃ 1
  let dx₁ : ℚ := x₂ - x₁; let dy₁ : ℚ := y₂ - y₁
  let dx₂ : ℚ := x₃ - x₁; let dy₂ : ℚ := y₃ - y₁
  let det : ℚ := dx₁ * dy₂ - dy₁ * dx₂
  have hdet_ne : det ≠ 0 := by
    intro hdet0
    have hdetR : (det : ℝ) = 0 := by exact_mod_cast hdet0
    let p₁ := latticePoint 2 z₁
    let p₂ := latticePoint 2 z₂
    let p₃ := latticePoint 2 z₃
    let u₁ := p₂ - p₁
    let u₂ := p₃ - p₁
    have hu₁ : u₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ h12.symm (latticePoint_injective 2 h))
    have hcol : ∃ t : ℝ, u₂ = t • u₁ := by
      have hu₁_or : u₁ 0 ≠ 0 ∨ u₁ 1 ≠ 0 := by
        by_contra hboth; push Not at hboth; apply hu₁; ext i; fin_cases i <;> simp [hboth]
      have hdet_alg : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0 := by
        dsimp [u₁, u₂, p₁, p₂, p₃, det, dx₁, dy₁, dx₂, dy₂, x₁, y₁, x₂, y₂, x₃, y₃] at hdetR ⊢
        push_cast at hdetR ⊢
        exact hdetR
      rcases hu₁_or with h0 | h1
      · refine ⟨u₂ 0 / u₁ 0, ?_⟩
        ext i; fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · simp only [PiLp.smul_apply, smul_eq_mul]
          have : u₂ 0 * u₁ 1 = u₁ 0 * u₂ 1 := by linarith
          calc u₂ 1 = (u₁ 0 * u₂ 1) / u₁ 0 := (mul_div_cancel_left₀ _ h0).symm
            _ = (u₂ 0 * u₁ 1) / u₁ 0 := by rw [this]
            _ = u₂ 0 / u₁ 0 * u₁ 1 := by ring
      · refine ⟨u₂ 1 / u₁ 1, ?_⟩
        ext i; fin_cases i
        · simp only [PiLp.smul_apply, smul_eq_mul]
          have : u₁ 0 * u₂ 1 = u₂ 0 * u₁ 1 := by linarith
          calc u₂ 0 = (u₂ 0 * u₁ 1) / u₁ 1 := (mul_div_cancel_right₀ _ h1).symm
            _ = (u₁ 0 * u₂ 1) / u₁ 1 := by rw [this]
            _ = u₂ 1 / u₁ 1 * u₁ 0 := by ring
        · simp [div_mul_cancel₀ _ h1]
    rcases hcol with ⟨t, ht⟩
    have hsq1 : ‖p₁ - c‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, mem_sphere.mp hz₁]
    have hsq2 : ‖p₂ - c‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, mem_sphere.mp hz₂]
    have hsq3 : ‖p₃ - c‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, mem_sphere.mp hz₃]
    have hd2 : p₂ - c = (p₁ - c) + u₁ := by dsimp [u₁]; abel
    have hd3 : p₃ - c = (p₁ - c) + t • u₁ := by rw [← ht]; dsimp [u₂]; abel
    rw [hd2, norm_add_sq_real] at hsq2
    rw [hd3, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right] at hsq3
    have hlin : 2 * inner ℝ (p₁ - c) u₁ + ‖u₁‖ ^ 2 = 0 := by linarith
    have hquad : t * (t - 1) * ‖u₁‖ ^ 2 = 0 := by
      calc t * (t - 1) * ‖u₁‖ ^ 2
          = (‖p₁ - c‖ ^ 2 + 2 * (t * inner ℝ (p₁ - c) u₁) + t ^ 2 * ‖u₁‖ ^ 2) -
              ‖p₁ - c‖ ^ 2 - t * (2 * inner ℝ (p₁ - c) u₁ + ‖u₁‖ ^ 2) := by ring
        _ = r ^ 2 - r ^ 2 - t * 0 := by rw [hsq3, hsq1, hlin]
        _ = 0 := by ring
    have hu₁_sq : ‖u₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₁)
    have ht01 : t = 0 ∨ t = 1 := by
      rcases mul_eq_zero.mp hquad with h1 | h2
      · rcases mul_eq_zero.mp h1 with ht0 | ht1
        · exact Or.inl ht0
        · exact Or.inr (sub_eq_zero.mp ht1)
      · exact absurd h2 hu₁_sq
    rcases ht01 with rfl | rfl
    · apply h13
      have : u₂ = 0 := by rw [ht, zero_smul]
      exact latticePoint_injective 2 (sub_eq_zero.mp this).symm
    · apply h23
      have hp32 : p₃ - p₁ = p₂ - p₁ := by
        rw [← show u₂ = p₃ - p₁ from rfl, ← show u₁ = p₂ - p₁ from rfl, ht, one_smul]
      exact latticePoint_injective 2 (sub_left_injective hp32).symm
  let b₁ : ℚ := (dx₁ ^ 2 + dy₁ ^ 2) / 2
  let b₂ : ℚ := (dx₂ ^ 2 + dy₂ ^ 2) / 2
  let cx : ℚ := (b₁ * dy₂ - b₂ * dy₁) / det
  let cy : ℚ := (dx₁ * b₂ - dx₂ * b₁) / det
  refine ⟨cx ^ 2 + cy ^ 2, ?_⟩
  have hsq1 : ((x₁ : ℝ) - c 0) ^ 2 + ((y₁ : ℝ) - c 1) ^ 2 = r ^ 2 := by
    rw [mem_sphere, dist_eq_norm] at hz₁
    have h1 : ‖latticePoint 2 z₁ - c‖ ^ 2 = r ^ 2 := by rw [hz₁]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [latticePoint_apply, Real.norm_eq_abs, sq_abs, x₁, y₁] using h1
  have hsq2 : ((x₂ : ℝ) - c 0) ^ 2 + ((y₂ : ℝ) - c 1) ^ 2 = r ^ 2 := by
    rw [mem_sphere, dist_eq_norm] at hz₂
    have h2 : ‖latticePoint 2 z₂ - c‖ ^ 2 = r ^ 2 := by rw [hz₂]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [latticePoint_apply, Real.norm_eq_abs, sq_abs, x₂, y₂] using h2
  have hsq3 : ((x₃ : ℝ) - c 0) ^ 2 + ((y₃ : ℝ) - c 1) ^ 2 = r ^ 2 := by
    rw [mem_sphere, dist_eq_norm] at hz₃
    have h3 : ‖latticePoint 2 z₃ - c‖ ^ 2 = r ^ 2 := by rw [hz₃]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h3
    simpa [latticePoint_apply, Real.norm_eq_abs, sq_abs, x₃, y₃] using h3
  have hlin1 : (dx₁ : ℝ) * (c 0 - (x₁ : ℝ)) + (dy₁ : ℝ) * (c 1 - (y₁ : ℝ)) = (b₁ : ℝ) := by
    dsimp [dx₁, dy₁, b₁]; push_cast
    linear_combination (hsq1 - hsq2) / 2
  have hlin2 : (dx₂ : ℝ) * (c 0 - (x₁ : ℝ)) + (dy₂ : ℝ) * (c 1 - (y₁ : ℝ)) = (b₂ : ℝ) := by
    dsimp [dx₂, dy₂, b₂]; push_cast
    linear_combination (hsq1 - hsq3) / 2
  have hdetR_ne : (det : ℝ) ≠ 0 := by exact_mod_cast hdet_ne
  have hcx_eq : c 0 - (x₁ : ℝ) = (cx : ℝ) := by
    dsimp [cx]; push_cast
    rw [eq_div_iff hdetR_ne]
    dsimp [det]; push_cast
    linear_combination (dy₂ : ℝ) * hlin1 - (dy₁ : ℝ) * hlin2
  have hcy_eq : c 1 - (y₁ : ℝ) = (cy : ℝ) := by
    dsimp [cy]; push_cast
    rw [eq_div_iff hdetR_ne]
    dsimp [det]; push_cast
    linear_combination -(dx₂ : ℝ) * hlin1 + (dx₁ : ℝ) * hlin2
  push_cast
  have hcx' : (x₁ : ℝ) - c 0 = -(cx : ℝ) := by linarith
  have hcy' : (y₁ : ℝ) - c 1 = -(cy : ℝ) := by linarith
  rw [hcx', hcy'] at hsq1
  linarith

/-- Planar Lemma (`\label{lem:Rbound}`, `[Zhao2025Aug, Theorem 9]`): for every non-negative
integer `n`, `√(n / π) < R_n < √2 + √(n / π)`. -/
theorem lubor_two_bounds (n : ℕ) :
    √((n : ℝ) / Real.pi) < lubor 2 n ∧ lubor 2 n < √2 + √((n : ℝ) / Real.pi) := by
  classical
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hgamma2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    have h2 : (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 := by norm_num
    rw [h2, Real.Gamma_nat_eq_factorial, Nat.factorial_one, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, zero_div, Real.sqrt_zero]
      exact lubor_pos le_rfl
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hge : √((n : ℝ) / Real.pi) ≤ lubor 2 n := by
        have hv := vol_le_lubor (n := n) le_rfl
        rw [Nat.cast_ofNat, hgamma2, mul_one, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_div (Nat.cast_nonneg n)] at hv
        exact hv
      refine lt_of_le_of_ne hge (fun heq ↦ ?_)
      have hex_lat : ∃ (c : EuclideanSpace ℝ (Fin 2)),
          IsLatticeSphere 2 c (lubor 2 n) := by
        by_cases hmac : IsMAC n
        · rcases hmac with ⟨c, hc⟩
          exact ⟨c, isLatticeCircle_of_isMAC hc⟩
        · let S : Finset ℕ := (Finset.range n).filter (fun m ↦ IsMAC m)
          have h0_mem : 0 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hn1, (isDMAC_zero le_rfl).1⟩
          have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
          let k := S.max' hS_ne
          have hk_mem := Finset.max'_mem S hS_ne
          have hk_lt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
          have hk_mac : IsMAC k := (Finset.mem_filter.mp hk_mem).2
          have hnon : ∀ j : ℕ, k < j → j ≤ n → ¬ IsMAC j := by
            intro j hkj hjn hj_mac
            rcases eq_or_lt_of_le hjn with rfl | hlt
            · exact hmac hj_mac
            · have hle := Finset.le_max' S j
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hj_mac⟩)
              omega
          have hlub_eq : lubor 2 n = lubor 2 k :=
            lubor_eq_of_non_dmac_interval le_rfl hk_mac hk_lt hnon
          rcases hk_mac with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          rw [hlub_eq]
          exact isLatticeCircle_of_isMAC hc
      obtain ⟨c, _, hD3⟩ := hex_lat
      obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hD3
      obtain ⟨q, hq⟩ := rational_sq_radius_of_three_lattice_points h12 h13 h23
        (mem_decorations.mp hz₁) (mem_decorations.mp hz₂) (mem_decorations.mp hz₃)
      rw [← heq, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) hpi_pos.le)] at hq
      apply irrational_pi
      refine ⟨(n : ℚ) / q, ?_⟩
      have hq_ne : (q : ℝ) ≠ 0 := by
        intro hq0; rw [hq0] at hq
        exact (div_pos (Nat.cast_pos.mpr hn1) hpi_pos).ne' hq
      push_cast
      rw [div_eq_iff hq_ne]
      have hmul : (n : ℝ) / Real.pi * Real.pi = (q : ℝ) * Real.pi := by rw [hq]
      rwa [div_mul_cancel₀ _ hpi_pos.ne', mul_comm] at hmul
  · have hu := lubor_lt_vol_add_sqrt (n := n) le_rfl
    rw [Nat.cast_ofNat, hgamma2, mul_one, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_div (Nat.cast_nonneg n)] at hu
    linarith

/-- Higher-dimensional volume-radius bounds (Section 7, line 657): for every `d ≥ 2` and `n ≥ 0`,
`(n Γ(d/2 + 1))^{1/d} / √π ≤ R_n^{(d)} < (n Γ(d/2 + 1))^{1/d} / √π + √d` unconditionally. See
`HigherDimBounds.lubor_dim_bounds_of_conjecture` and `lubor_dim_bounds_of_transcendental_pi` for
the strict lower bound `< R_n^{(d)}` under `ExistsVolNEnclosingSphereConjecture d`. -/
theorem lubor_dim_bounds {d n : ℕ} (hd : 2 ≤ d) :
    ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi ≤ lubor d n ∧
    lubor d n < ((n : ℝ) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((1 : ℝ) / d) / √Real.pi + √(d : ℝ) :=
  ⟨vol_le_lubor hd, lubor_lt_vol_add_sqrt hd⟩

end Papers.arxiv_2609_16081
