module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Nowak-Kępczyk, "Long-Lived
   Carpet-Like Transients in Time-Dependent Modular Discrete Laplacian Dynamics",
   arXiv:2609.20416, https://arxiv.org/abs/2609.20416v1, DOI:
   https://doi.org/10.1016/j.chaos.2026.119230. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20416.Observables

import Papers.arxiv_2609_20416.AlgebraicStructure

/-!
# Parity Synchronization and Higher-Odd Modulus Classes

This module formalizes the local parity calculus, degree-threshold synchronization lemma, global
trajectory and observable coincidence across single-insertion and periodic-insertion schedules,
sharpness counterexamples, and sub-threshold ternary coincidence characterization for modular
discrete Laplacian dynamics on $\mathbb{Z}^2$.

## Main declarations

- **Local Parity Calculus and Higher-Odd Parity Table**: `intCast_modRep_of_abs_lt`,
  `modRep_mod_two_of_odd_of_abs_lt`, `modRep_mod_two_eq_of_odd_of_abs_lt`,
  `modRep_eq_zero_iff_of_abs_lt`, `parity_table_higher_odd`, `parity_table_five`,
  `parity_table_seven`, `parity_table_nine`.
- **Integer-Linearity Parity Transfer and Degree-Threshold Synchronization**:
  `modularStep_two_eq_of_mod_two_eq`, `modularStep_mod_two_eq_of_card_eq_four`,
  `modularStep_two_modularStep_eq_of_card_eq_four`, `modularStep_mod_two_eq_of_card_lt`,
  `modularStep_two_modularStep_eq_of_card_lt`, `support_modularStep_eq_of_card_lt`.
- **Global Trajectory, Support, Density, and Entropy Synchronization**:
  `evolve_singleInsertSchedule_eq_of_odd_gt_card`,
  `support_evolve_singleInsertSchedule_eq_of_odd_gt_card`,
  `trajDensity_singleInsertSchedule_eq_of_odd_gt_card`,
  `evolve_periodicInsertSchedule_eq_of_odd_gt_card`,
  `configsCoincide_evolve_periodicInsertSchedule_of_odd_gt_card`,
  `evolve_periodicInsertSchedule_mod_two_eq_of_odd_gt_card`,
  `evolve_five_seven_nine_vonNeumann`, `evolve_five_seven_nine_diagNeumann`,
  `evolve_nine_eleven_thirteen_moore`, `commonBinaryCheckpoints`, `card_commonBinaryCheckpoints`,
  `evolve_coincide_on_commonBinaryCheckpoints`,
  `support_evolve_periodicInsertSchedule_eq_of_odd_gt_card`,
  `boundingPolygon_evolve_periodicInsertSchedule_eq_of_odd_gt_card`,
  `latticeEnvelope_evolve_periodicInsertSchedule_eq_of_odd_gt_card`,
  `trajDensity_periodicInsertSchedule_eq_of_odd_gt_card`,
  `windowMeanDensity_periodicInsertSchedule_eq_of_odd_gt_card`,
  `windowDensitySD_periodicInsertSchedule_eq_of_odd_gt_card`,
  `windowDensityCV_periodicInsertSchedule_eq_of_odd_gt_card`,
  `colorEntropy_periodicInsertSchedule_eq_of_odd_gt_card`.
- **Threshold Sharpness and Sub-Threshold Ternary Characterization**:
  `evolve_vonNeumann_pointSeed_two_five_ne_seven`,
  `evolve_vonNeumann_pointSeed_five_seven_divergence_recovery`,
  `evolve_vonNeumann_pointSeed_three_ne_five`, `evolve_diagNeumann_pointSeed_three_ne_five`,
  `evolve_moore_pointSeed_five_ne_nine`, `modularStep_three_mod_two_eq_iff_mem_Icc`,
  `evolve_vonNeumann_square2Seed_three_eq_five_step_three`.

## Source correspondence

- Section 3.3:
  `evolve_singleInsertSchedule_eq_of_odd_gt_card`,
  `support_evolve_singleInsertSchedule_eq_of_odd_gt_card`,
  `trajDensity_singleInsertSchedule_eq_of_odd_gt_card`.
- Section 3.4.1: `intCast_modRep_of_abs_lt`, `modRep_mod_two_of_odd_of_abs_lt`,
  `modRep_mod_two_eq_of_odd_of_abs_lt`, `modRep_eq_zero_iff_of_abs_lt`, `parity_table_higher_odd`,
  `parity_table_five`, `parity_table_seven`, `parity_table_nine`,
  `modularStep_two_eq_of_mod_two_eq`, `modularStep_mod_two_eq_of_card_eq_four`,
  `modularStep_two_modularStep_eq_of_card_eq_four`, `modularStep_mod_two_eq_of_card_lt`,
  `modularStep_two_modularStep_eq_of_card_lt`, `support_modularStep_eq_of_card_lt`,
  `evolve_periodicInsertSchedule_eq_of_odd_gt_card`,
  `configsCoincide_evolve_periodicInsertSchedule_of_odd_gt_card`,
  `evolve_five_seven_nine_vonNeumann`, `evolve_five_seven_nine_diagNeumann`,
  `evolve_nine_eleven_thirteen_moore`, `commonBinaryCheckpoints`, `card_commonBinaryCheckpoints`,
  `evolve_coincide_on_commonBinaryCheckpoints`, `evolve_vonNeumann_pointSeed_two_five_ne_seven`,
  `evolve_vonNeumann_pointSeed_five_seven_divergence_recovery`,
  `evolve_vonNeumann_pointSeed_three_ne_five`, `evolve_diagNeumann_pointSeed_three_ne_five`,
  `evolve_moore_pointSeed_five_ne_nine`, `modularStep_three_mod_two_eq_iff_mem_Icc`,
  `evolve_vonNeumann_square2Seed_three_eq_five_step_three`.
- Section 3.4.2:
  `support_evolve_periodicInsertSchedule_eq_of_odd_gt_card`,
  `boundingPolygon_evolve_periodicInsertSchedule_eq_of_odd_gt_card`,
  `latticeEnvelope_evolve_periodicInsertSchedule_eq_of_odd_gt_card`,
  `trajDensity_periodicInsertSchedule_eq_of_odd_gt_card`,
  `windowMeanDensity_periodicInsertSchedule_eq_of_odd_gt_card`,
  `windowDensitySD_periodicInsertSchedule_eq_of_odd_gt_card`,
  `windowDensityCV_periodicInsertSchedule_eq_of_odd_gt_card`,
  `colorEntropy_periodicInsertSchedule_eq_of_odd_gt_card`.

## Formalization Notes

None.
-/

@[expose] public section

namespace ModularLaplacian

/-! ### Local Parity Calculus and Higher-Odd Parity Table -/

/-- Piecewise formula for the standard modular representative $[x]_k$ when $|x| < k$:
$[x]_k = x$ for $x \ge 0$, and $[x]_k = k + x$ for $x < 0$. -/
theorem intCast_modRep_of_abs_lt {x : ℤ} {k : ℕ} (hk : |x| < (k : ℤ)) :
    (modRep x k : ℤ) = if 0 ≤ x then x else (k : ℤ) + x := by
  obtain ⟨hneg, hpos⟩ := abs_lt.mp hk
  split_ifs with hx0
  · exact modRep_of_nonneg_of_lt hx0 hpos
  · exact modRep_of_neg_of_neg_le hneg.le (not_le.mp hx0)

/-- For any odd modulus $k$ and integer $x$ with $|x| < k$, the parity $[x]_k \bmod 2$ equals
$x \bmod 2$ when $x \ge 0$ and $(x + 1) \bmod 2$ when $x < 0$, independently of $k$. -/
theorem modRep_mod_two_of_odd_of_abs_lt {x : ℤ} {k : ℕ} (hk_odd : Odd k) (hk : |x| < (k : ℤ)) :
    modRep x k % 2 = if 0 ≤ x then (x % 2).toNat else ((x + 1) % 2).toNat := by
  have hrep := intCast_modRep_of_abs_lt hk
  obtain ⟨m, rfl⟩ := hk_odd
  split_ifs at hrep ⊢ <;> omega

/-- For any odd moduli $k$ and $\ell$ strictly exceeding $|x|$, the modular representatives
$[x]_k$ and $[x]_\ell$ have identical parity modulo $2$. -/
theorem modRep_mod_two_eq_of_odd_of_abs_lt {x : ℤ} {k ℓ : ℕ}
    (hk_odd : Odd k) (hℓ_odd : Odd ℓ) (hk : |x| < (k : ℤ)) (hℓ : |x| < (ℓ : ℤ)) :
    modRep x k % 2 = modRep x ℓ % 2 := by
  rw [modRep_mod_two_of_odd_of_abs_lt hk_odd hk, modRep_mod_two_of_odd_of_abs_lt hℓ_odd hℓ]

/-- Whenever $|x| < k$, the modular representative $[x]_k$ vanishes if and only if $x = 0$. -/
theorem modRep_eq_zero_iff_of_abs_lt {x : ℤ} {k : ℕ} (hk : |x| < (k : ℤ)) :
    modRep x k = 0 ↔ x = 0 := by
  have hrep := intCast_modRep_of_abs_lt hk
  obtain ⟨hneg, hpos⟩ := abs_lt.mp hk
  split_ifs at hrep <;> omega

/-- Unified $9$-entry parity table across $x \in \{-4, -3, -2, -1, 0, 1, 2, 3, 4\}$ for every odd
modulus $k > 4$: $([x]_k \bmod 2)_{x = -4}^4 = [1, 0, 1, 0, 0, 1, 0, 1, 0]$. -/
theorem parity_table_higher_odd {k : ℕ} (hk_odd : Odd k) (hk : 4 < k) :
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fun x ↦ modRep x k % 2) =
      [1, 0, 1, 0, 0, 1, 0, 1, 0] := by
  have h : ∀ x ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ),
      modRep x k % 2 = if 0 ≤ x then (x % 2).toNat else ((x + 1) % 2).toNat := by
    intro x hx
    refine modRep_mod_two_of_odd_of_abs_lt hk_odd (abs_lt.mpr ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [List.map_congr_left h]
  decide

/-- Explicit $9$-entry parity table of $[x]_5 \bmod 2$ on $\{-4, \ldots, 4\}$. -/
theorem parity_table_five :
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fun x ↦ modRep x 5 % 2) =
      [1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  parity_table_higher_odd (by decide) (by decide)

/-- Explicit $9$-entry parity table of $[x]_7 \bmod 2$ on $\{-4, \ldots, 4\}$. -/
theorem parity_table_seven :
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fun x ↦ modRep x 7 % 2) =
      [1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  parity_table_higher_odd (by decide) (by decide)

/-- Explicit $9$-entry parity table of $[x]_9 \bmod 2$ on $\{-4, \ldots, 4\}$. -/
theorem parity_table_nine :
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (fun x ↦ modRep x 9 % 2) =
      [1, 0, 1, 0, 0, 1, 0, 1, 0] :=
  parity_table_higher_odd (by decide) (by decide)

/-! ### Integer-Linearity Parity Transfer and Degree-Threshold Synchronization -/

/-- Integer-linearity parity transfer: if two configurations $u$ and $v$ have identical pointwise
parity modulo $2$, then one binary Laplacian update maps them to the exact same configuration. -/
theorem modularStep_two_eq_of_mod_two_eq {M : Finset (ℤ × ℤ)} {u v : ℤ × ℤ → ℕ}
    (h : ∀ p, u p % 2 = v p % 2) :
    modularStep M 2 u = modularStep M 2 v := by
  ext p
  have hf : (fun q ↦ (u q : ZMod 2)) = (fun q ↦ (v q : ZMod 2)) :=
    funext fun q ↦ (ZMod.natCast_eq_natCast_iff (u q) (v q) 2).mpr (h q)
  rw [modularStep_apply, modularStep_apply, modRep_eq_zmod_val, modRep_eq_zmod_val,
    ← laplacianEnd_zmod_natCast, ← laplacianEnd_zmod_natCast, hf]

/-- General degree-threshold parity invariance: for any finite mask $M$, binary configuration $u$,
and odd moduli $k, \ell > |M|$, the post-insertion configurations $[L_M u]_k$ and $[L_M u]_\ell$
agree modulo $2$ at every lattice site. -/
theorem modularStep_mod_two_eq_of_card_lt {M : Finset (ℤ × ℤ)} {u : ℤ × ℤ → ℕ}
    (hu : IsBinaryConfig u) {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ)
    (hk : M.card < k) (hℓ : M.card < ℓ) (p : ℤ × ℤ) :
    modularStep M k u p % 2 = modularStep M ℓ u p % 2 := by
  have habs : |maskLaplacian M u p| ≤ (M.card : ℤ) :=
    abs_maskLaplacian_le_card_of_isBinaryConfig hu p
  rw [modularStep_apply, modularStep_apply]
  exact modRep_mod_two_eq_of_odd_of_abs_lt hk_odd hℓ_odd (by omega) (by omega)

/-- General degree-threshold synchronization: for any finite mask $M$, binary configuration $u$,
and odd moduli $k, \ell > |M|$, one binary update after a modulo-$k$ or modulo-$\ell$ step yields
the exact same binary configuration $[L_M [L_M u]_k]_2 = [L_M [L_M u]_\ell]_2$. -/
theorem modularStep_two_modularStep_eq_of_card_lt {M : Finset (ℤ × ℤ)} {u : ℤ × ℤ → ℕ}
    (hu : IsBinaryConfig u) {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ)
    (hk : M.card < k) (hℓ : M.card < ℓ) :
    modularStep M 2 (modularStep M k u) = modularStep M 2 (modularStep M ℓ u) :=
  modularStep_two_eq_of_mod_two_eq (modularStep_mod_two_eq_of_card_lt hu hk_odd hℓ_odd hk hℓ)

/-- Support invariance above the mask-degree threshold: for any binary configuration $u$ and moduli
$k, \ell > |M|$, the supports of $[L_M u]_k$ and $[L_M u]_\ell$ coincide identically. -/
theorem support_modularStep_eq_of_card_lt {M : Finset (ℤ × ℤ)} {u : ℤ × ℤ → ℕ}
    (hu : IsBinaryConfig u) {k ℓ : ℕ} (hk : M.card < k) (hℓ : M.card < ℓ) :
    Function.support (modularStep M k u) = Function.support (modularStep M ℓ u) := by
  ext p
  have habs : |maskLaplacian M u p| ≤ (M.card : ℤ) :=
    abs_maskLaplacian_le_card_of_isBinaryConfig hu p
  have hlt_k : |maskLaplacian M u p| < (k : ℤ) := by omega
  have hlt_ℓ : |maskLaplacian M u p| < (ℓ : ℤ) := by omega
  simp only [Function.mem_support, modularStep_apply, ne_eq,
    modRep_eq_zero_iff_of_abs_lt hlt_k, modRep_eq_zero_iff_of_abs_lt hlt_ℓ]

/-- Degree-$4$ pointwise parity invariance: for any finite mask $M$ with $|M| = 4$, binary
configuration $u$, and odd moduli $k, \ell > 4$, $[L_M u]_k \equiv [L_M u]_\ell \pmod 2$ at every
lattice site $p \in \mathbb{Z}^2$. -/
theorem modularStep_mod_two_eq_of_card_eq_four {M : Finset (ℤ × ℤ)} (hM : M.card = 4)
    {u : ℤ × ℤ → ℕ} (hu : IsBinaryConfig u) {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ)
    (hk : 4 < k) (hℓ : 4 < ℓ) (p : ℤ × ℤ) :
    modularStep M k u p % 2 = modularStep M ℓ u p % 2 :=
  modularStep_mod_two_eq_of_card_lt hu hk_odd hℓ_odd (hM ▸ hk) (hM ▸ hℓ) p

/-- Degree-$4$ higher-odd synchronization lemma: for any finite mask $M$ with $|M| = 4$, binary
configuration $u$, and odd moduli $k, \ell > 4$, one subsequent binary update produces identical
configurations $[L_M [L_M u]_k]_2 = [L_M [L_M u]_\ell]_2$. -/
theorem modularStep_two_modularStep_eq_of_card_eq_four {M : Finset (ℤ × ℤ)} (hM : M.card = 4)
    {u : ℤ × ℤ → ℕ} (hu : IsBinaryConfig u) {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ)
    (hk : 4 < k) (hℓ : 4 < ℓ) :
    modularStep M 2 (modularStep M k u) = modularStep M 2 (modularStep M ℓ u) :=
  modularStep_two_modularStep_eq_of_card_lt hu hk_odd hℓ_odd (hM ▸ hk) (hM ▸ hℓ)

/-! ### Global Trajectory, Support, Density, and Entropy Synchronization -/

/-- **Single-insertion higher-odd trajectory synchronization**: for any finite mask $M$, initial
seed $u_0$, and odd moduli $k, \ell > |M|$, the single-insertion schedules $\eta_k$ and $\eta_\ell$
produce identical configurations at every step $t \neq 2$. -/
theorem evolve_singleInsertSchedule_eq_of_odd_gt_card (M : Finset (ℤ × ℤ)) (u₀ : ℤ × ℤ → ℕ)
    {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ) (hk : M.card < k) (hℓ : M.card < ℓ)
    {t : ℕ} (ht : t ≠ 2) :
    evolve M (singleInsertSchedule k) u₀ t = evolve M (singleInsertSchedule ℓ) u₀ t := by
  rcases t with _ | _ | _ | r
  · rfl
  · rw [evolve_succ, evolve_zero, singleInsertSchedule_one,
      evolve_succ, evolve_zero, singleInsertSchedule_one]
  · exact False.elim (ht rfl)
  · have h3 : evolve M (singleInsertSchedule k) u₀ 3 =
        evolve M (singleInsertSchedule ℓ) u₀ 3 := by
      rw [evolve_succ, evolve_succ, evolve_succ, evolve_zero,
        singleInsertSchedule_of_three_le (le_refl 3), singleInsertSchedule_two,
        singleInsertSchedule_one,
        evolve_succ, evolve_succ, evolve_succ, evolve_zero,
        singleInsertSchedule_of_three_le (le_refl 3), singleInsertSchedule_two,
        singleInsertSchedule_one]
      exact modularStep_two_modularStep_eq_of_card_lt
        (isBinaryConfig_modularStep_two M u₀) hk_odd hℓ_odd hk hℓ
    have hsplit : r + 3 = 3 + r := Nat.add_comm r 3
    rw [hsplit, evolve_add, evolve_add, h3]
    refine evolve_congr_schedule fun j hj1 _ ↦ ?_
    rw [singleInsertSchedule_of_three_le (by omega), singleInsertSchedule_of_three_le (by omega)]

/-- **All-time support synchronization under $\eta_k$**: for any finite mask $M$, initial seed
$u_0$, and odd moduli $k, \ell > |M|$, the active support $\mathrm{supp}(u_t)$ under
`singleInsertSchedule k` and `singleInsertSchedule ℓ` coincides at every step $t \ge 0$ (including
the insertion step $t = 2$). -/
theorem support_evolve_singleInsertSchedule_eq_of_odd_gt_card (M : Finset (ℤ × ℤ))
    (u₀ : ℤ × ℤ → ℕ) {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ)
    (hk : M.card < k) (hℓ : M.card < ℓ) (t : ℕ) :
    Function.support (evolve M (singleInsertSchedule k) u₀ t) =
      Function.support (evolve M (singleInsertSchedule ℓ) u₀ t) := by
  by_cases ht : t = 2
  · subst ht
    rw [evolve_succ, evolve_succ, evolve_zero, singleInsertSchedule_two, singleInsertSchedule_one,
      evolve_succ, evolve_succ, evolve_zero, singleInsertSchedule_two, singleInsertSchedule_one]
    exact support_modularStep_eq_of_card_lt (isBinaryConfig_modularStep_two M u₀) hk hℓ
  · rw [evolve_singleInsertSchedule_eq_of_odd_gt_card M u₀ hk_odd hℓ_odd hk hℓ ht]

/-- **Relative-density trajectory synchronization under $\eta_k$**: for any finite mask $M$,
initial seed $u_0$, and odd moduli $k, \ell > |M|$, the relative-density trajectories under
$\eta_k$ and $\eta_\ell$ are identically equal across all iterations $t \ge 0$. -/
theorem trajDensity_singleInsertSchedule_eq_of_odd_gt_card (M : Finset (ℤ × ℤ))
    (u₀ : ℤ × ℤ → ℕ) {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ)
    (hk : M.card < k) (hℓ : M.card < ℓ) :
    trajDensity M (singleInsertSchedule k) u₀ =
      trajDensity M (singleInsertSchedule ℓ) u₀ := by
  ext t
  rw [trajDensity_apply, trajDensity_apply]
  exact relativeDensity_congr_support
    (support_evolve_singleInsertSchedule_eq_of_odd_gt_card M u₀ hk_odd hℓ_odd hk hℓ t)

/-- Simultaneous inductive invariant for periodic-insertion schedules $\sigma_{k, s}$ and
$\sigma_{\ell, s}$ when $k, \ell > |M|$ are odd: exact configuration equality at all binary phases,
pointwise parity equality at all steps, and exact support equality at all steps. -/
private lemma periodicInsertSchedule_sync_invariant (M : Finset (ℤ × ℤ)) (u₀ : ℤ × ℤ → ℕ) (s : ℕ)
    {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ) (hk : M.card < k) (hℓ : M.card < ℓ) (t : ℕ) :
    ((t = 0 ∨ (t - 1) % (s + 2) ≠ 1) →
        evolve M (periodicInsertSchedule k s) u₀ t =
          evolve M (periodicInsertSchedule ℓ s) u₀ t) ∧
      (∀ p, evolve M (periodicInsertSchedule k s) u₀ t p % 2 =
        evolve M (periodicInsertSchedule ℓ s) u₀ t p % 2) ∧
      Function.support (evolve M (periodicInsertSchedule k s) u₀ t) =
        Function.support (evolve M (periodicInsertSchedule ℓ s) u₀ t) := by
  induction t with
  | zero =>
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩
  | succ n ih =>
    rcases ih with ⟨ih_eq, ih_mod, _⟩
    by_cases hn : n % (s + 2) = 1
    · have hn_pos : 1 ≤ n := by
        rcases eq_or_ne n 0 with rfl | hne
        · simp at hn
        · exact Nat.one_le_iff_ne_zero.mpr hne
      have hn_prev : (n - 1) % (s + 2) ≠ 1 := by
        have hdiv : (s + 2) * (n / (s + 2)) + n % (s + 2) = n := Nat.div_add_mod n (s + 2)
        have hsub : n - 1 = (s + 2) * (n / (s + 2)) := by omega
        rw [hsub, Nat.mul_mod_right]
        decide
      have hun_eq : evolve M (periodicInsertSchedule k s) u₀ n =
          evolve M (periodicInsertSchedule ℓ s) u₀ n :=
        ih_eq (Or.inr hn_prev)
      have hbin_n : IsBinaryConfig (evolve M (periodicInsertSchedule k s) u₀ n) := by
        refine isBinaryConfig_evolve_of_eq_two hn_pos ?_
        rw [periodicInsertSchedule_eq_ite k s hn_pos, ite_eq_right hn_prev]
      have hk_step : periodicInsertSchedule k s (n + 1) = k := by
        rw [periodicInsertSchedule_eq_ite k s (by omega), Nat.add_sub_cancel, ite_eq_left hn]
      have hℓ_step : periodicInsertSchedule ℓ s (n + 1) = ℓ := by
        rw [periodicInsertSchedule_eq_ite ℓ s (by omega), Nat.add_sub_cancel, ite_eq_left hn]
      rw [evolve_succ, evolve_succ, hk_step, hℓ_step, ← hun_eq]
      refine ⟨?_, ?_, ?_⟩
      · rintro (h0 | hne)
        · omega
        · rw [Nat.add_sub_cancel] at hne
          exact False.elim (hne hn)
      · exact modularStep_mod_two_eq_of_card_lt hbin_n hk_odd hℓ_odd hk hℓ
      · exact support_modularStep_eq_of_card_lt hbin_n hk hℓ
    · have hk_step : periodicInsertSchedule k s (n + 1) = 2 := by
        rw [periodicInsertSchedule_eq_ite k s (by omega), Nat.add_sub_cancel, ite_eq_right hn]
      have hℓ_step : periodicInsertSchedule ℓ s (n + 1) = 2 := by
        rw [periodicInsertSchedule_eq_ite ℓ s (by omega), Nat.add_sub_cancel, ite_eq_right hn]
      have heq_succ : evolve M (periodicInsertSchedule k s) u₀ (n + 1) =
          evolve M (periodicInsertSchedule ℓ s) u₀ (n + 1) := by
        rw [evolve_succ, evolve_succ, hk_step, hℓ_step]
        exact modularStep_two_eq_of_mod_two_eq ih_mod
      exact ⟨fun _ ↦ heq_succ, fun p ↦ by rw [heq_succ], by rw [heq_succ]⟩

/-- **Periodic-insertion higher-odd configuration synchronization**: for any finite mask $M$,
initial seed $u_0$, binary-tail length $s$, and odd moduli $k, \ell > |M|$, the evolutions under
$\sigma_{k, s} = [2, k, 2^s]^\infty$ and $\sigma_{\ell, s} = [2, \ell, 2^s]^\infty$ coincide
identically at $t = 0$ and at every binary phase $(t - 1) \bmod (s + 2) \neq 1$. -/
theorem evolve_periodicInsertSchedule_eq_of_odd_gt_card (M : Finset (ℤ × ℤ))
    (u₀ : ℤ × ℤ → ℕ) (s : ℕ) {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ)
    (hk : M.card < k) (hℓ : M.card < ℓ) {t : ℕ}
    (hbin : t = 0 ∨ (t - 1) % (s + 2) ≠ 1) :
    evolve M (periodicInsertSchedule k s) u₀ t =
      evolve M (periodicInsertSchedule ℓ s) u₀ t :=
  (periodicInsertSchedule_sync_invariant M u₀ s hk_odd hℓ_odd hk hℓ t).1 hbin

/-- Pointwise `ConfigsCoincide` formulation of higher-odd trajectory synchronization under
$\sigma_{k, s}$ and $\sigma_{\ell, s}$ at every binary phase. -/
theorem configsCoincide_evolve_periodicInsertSchedule_of_odd_gt_card (M : Finset (ℤ × ℤ))
    (u₀ : ℤ × ℤ → ℕ) (s : ℕ) {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ)
    (hk : M.card < k) (hℓ : M.card < ℓ) {t : ℕ}
    (hbin : t = 0 ∨ (t - 1) % (s + 2) ≠ 1) :
    ConfigsCoincide (evolve M (periodicInsertSchedule k s) u₀ t)
      (evolve M (periodicInsertSchedule ℓ s) u₀ t) := by
  rw [configsCoincide_iff_eq]
  exact evolve_periodicInsertSchedule_eq_of_odd_gt_card M u₀ s hk_odd hℓ_odd hk hℓ hbin

/-- At every step $t \ge 0$ (including every non-binary insertion step
$(t - 1) \bmod (s + 2) = 1$), the evolved configurations under $\sigma_{k, s}$ and
$\sigma_{\ell, s}$ for odd $k, \ell > |M|$ have identical pointwise parity modulo $2$. -/
theorem evolve_periodicInsertSchedule_mod_two_eq_of_odd_gt_card (M : Finset (ℤ × ℤ))
    (u₀ : ℤ × ℤ → ℕ) (s : ℕ) {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ)
    (hk : M.card < k) (hℓ : M.card < ℓ) (t : ℕ) (p : ℤ × ℤ) :
    evolve M (periodicInsertSchedule k s) u₀ t p % 2 =
      evolve M (periodicInsertSchedule ℓ s) u₀ t p % 2 :=
  (periodicInsertSchedule_sync_invariant M u₀ s hk_odd hℓ_odd hk hℓ t).2.1 p

/-- Under `vonNeumannMask` ($d_M = 4$), the higher odd schedules $\sigma_{5, s}$, $\sigma_{7, s}$,
and $\sigma_{9, s}$ produce identical complete configurations $u_t^{(5)} = u_t^{(7)} = u_t^{(9)}$
at every binary phase, for every initial seed $u_0$ and tail length $s$. -/
theorem evolve_five_seven_nine_vonNeumann (u₀ : ℤ × ℤ → ℕ) (s : ℕ) {t : ℕ}
    (hbin : t = 0 ∨ (t - 1) % (s + 2) ≠ 1) :
    evolve vonNeumannMask (periodicInsertSchedule 5 s) u₀ t =
        evolve vonNeumannMask (periodicInsertSchedule 7 s) u₀ t ∧
      evolve vonNeumannMask (periodicInsertSchedule 7 s) u₀ t =
        evolve vonNeumannMask (periodicInsertSchedule 9 s) u₀ t :=
  ⟨evolve_periodicInsertSchedule_eq_of_odd_gt_card vonNeumannMask u₀ s (by decide) (by decide)
      (by rw [card_vonNeumannMask]; decide) (by rw [card_vonNeumannMask]; decide) hbin,
    evolve_periodicInsertSchedule_eq_of_odd_gt_card vonNeumannMask u₀ s (by decide) (by decide)
      (by rw [card_vonNeumannMask]; decide) (by rw [card_vonNeumannMask]; decide) hbin⟩

/-- Under `diagNeumannMask` ($d_M = 4$), the higher odd schedules $\sigma_{5, s}$, $\sigma_{7, s}$,
and $\sigma_{9, s}$ produce identical complete configurations $u_t^{(5)} = u_t^{(7)} = u_t^{(9)}$
at every binary phase, for every initial seed $u_0$ and tail length $s$. -/
theorem evolve_five_seven_nine_diagNeumann (u₀ : ℤ × ℤ → ℕ) (s : ℕ) {t : ℕ}
    (hbin : t = 0 ∨ (t - 1) % (s + 2) ≠ 1) :
    evolve diagNeumannMask (periodicInsertSchedule 5 s) u₀ t =
        evolve diagNeumannMask (periodicInsertSchedule 7 s) u₀ t ∧
      evolve diagNeumannMask (periodicInsertSchedule 7 s) u₀ t =
        evolve diagNeumannMask (periodicInsertSchedule 9 s) u₀ t :=
  ⟨evolve_periodicInsertSchedule_eq_of_odd_gt_card diagNeumannMask u₀ s (by decide) (by decide)
      (by rw [card_diagNeumannMask]; decide) (by rw [card_diagNeumannMask]; decide) hbin,
    evolve_periodicInsertSchedule_eq_of_odd_gt_card diagNeumannMask u₀ s (by decide) (by decide)
      (by rw [card_diagNeumannMask]; decide) (by rw [card_diagNeumannMask]; decide) hbin⟩

/-- Under `mooreMask` ($d_M = 8$), the odd moduli $k = 9, 11, 13$ form a synchronized class:
$u_t^{(9)} = u_t^{(11)} = u_t^{(13)}$ at every binary phase, for every initial seed $u_0$ and tail
length $s$. -/
theorem evolve_nine_eleven_thirteen_moore (u₀ : ℤ × ℤ → ℕ) (s : ℕ) {t : ℕ}
    (hbin : t = 0 ∨ (t - 1) % (s + 2) ≠ 1) :
    evolve mooreMask (periodicInsertSchedule 9 s) u₀ t =
        evolve mooreMask (periodicInsertSchedule 11 s) u₀ t ∧
      evolve mooreMask (periodicInsertSchedule 11 s) u₀ t =
        evolve mooreMask (periodicInsertSchedule 13 s) u₀ t :=
  ⟨evolve_periodicInsertSchedule_eq_of_odd_gt_card mooreMask u₀ s (by decide) (by decide)
      (by rw [card_mooreMask]; decide) (by rw [card_mooreMask]; decide) hbin,
    evolve_periodicInsertSchedule_eq_of_odd_gt_card mooreMask u₀ s (by decide) (by decide)
      (by rw [card_mooreMask]; decide) (by rw [card_mooreMask]; decide) hbin⟩

/-- The finite set of non-trivial global iterations $2 \le t \le 100$ that are simultaneously binary
phases for all three short-tail periodic schedules $s = 0, 1, 2$ ($[2, k]^\infty$,
$[2, k, 2]^\infty$, and $[2, k, 2, 2]^\infty$). -/
def commonBinaryCheckpoints : Finset ℕ :=
  (Finset.Icc 2 100).filter (fun t ↦ (t - 1) % 2 ≠ 1 ∧ (t - 1) % 3 ≠ 1 ∧ (t - 1) % 4 ≠ 1)

theorem commonBinaryCheckpoints_def :
    commonBinaryCheckpoints =
      (Finset.Icc 2 100).filter (fun t ↦ (t - 1) % 2 ≠ 1 ∧ (t - 1) % 3 ≠ 1 ∧ (t - 1) % 4 ≠ 1) :=
  rfl

@[simp, grind =]
theorem mem_commonBinaryCheckpoints_iff {t : ℕ} :
    t ∈ commonBinaryCheckpoints ↔
      (2 ≤ t ∧ t ≤ 100) ∧ (t - 1) % 2 ≠ 1 ∧ (t - 1) % 3 ≠ 1 ∧ (t - 1) % 4 ≠ 1 := by
  rw [commonBinaryCheckpoints_def, Finset.mem_filter, Finset.mem_Icc]

/-- Excluding the initial binary step $t = 1$, there are exactly $33$ matched binary checkpoints in
$2 \le t \le 100$ shared across $s = 0, 1, 2$. -/
@[simp, grind =]
theorem card_commonBinaryCheckpoints : commonBinaryCheckpoints.card = 33 := by
  decide

/-- For any degree-$4$ mask $M$, any initial seed $u_0$, any short binary tail $s \in \{0, 1, 2\}$,
and every matched checkpoint $t \in \mathrm{commonBinaryCheckpoints}$, the higher odd moduli
$k = 5, 7, 9$ produce the exact same spatial configuration $u_t^{(5)} = u_t^{(7)} = u_t^{(9)}$. -/
theorem evolve_coincide_on_commonBinaryCheckpoints {M : Finset (ℤ × ℤ)} (hM : M.card = 4)
    (u₀ : ℤ × ℤ → ℕ) {s : ℕ} (hs : s ≤ 2) {t : ℕ} (ht : t ∈ commonBinaryCheckpoints) :
    evolve M (periodicInsertSchedule 5 s) u₀ t =
        evolve M (periodicInsertSchedule 7 s) u₀ t ∧
      evolve M (periodicInsertSchedule 7 s) u₀ t =
        evolve M (periodicInsertSchedule 9 s) u₀ t := by
  rw [mem_commonBinaryCheckpoints_iff] at ht
  rcases ht with ⟨_, h2, h3, h4⟩
  have hbin : t = 0 ∨ (t - 1) % (s + 2) ≠ 1 := by
    right
    rcases s with _ | _ | _ | _
    · exact h2
    · exact h3
    · exact h4
    · omega
  exact ⟨evolve_periodicInsertSchedule_eq_of_odd_gt_card M u₀ s (by decide) (by decide)
      (by omega) (by omega) hbin,
    evolve_periodicInsertSchedule_eq_of_odd_gt_card M u₀ s (by decide) (by decide)
      (by omega) (by omega) hbin⟩

/-- **All-time support synchronization under $\sigma_{k, s}$**: for any finite mask $M$, initial
seed $u_0$, tail length $s$, and odd moduli $k, \ell > |M|$, the active supports
$\mathrm{supp}(u_t)$ under $\sigma_{k, s}$ and $\sigma_{\ell, s}$ coincide at every iteration
$t \ge 0$ (both binary and non-binary steps). -/
theorem support_evolve_periodicInsertSchedule_eq_of_odd_gt_card (M : Finset (ℤ × ℤ))
    (u₀ : ℤ × ℤ → ℕ) (s : ℕ) {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ)
    (hk : M.card < k) (hℓ : M.card < ℓ) (t : ℕ) :
    Function.support (evolve M (periodicInsertSchedule k s) u₀ t) =
      Function.support (evolve M (periodicInsertSchedule ℓ s) u₀ t) :=
  (periodicInsertSchedule_sync_invariant M u₀ s hk_odd hℓ_odd hk hℓ t).2.2

/-- All-time coincidence of the convex bounding polygon $P_t = \mathrm{conv}(A_t)$ under
$\sigma_{k, s}$ and $\sigma_{\ell, s}$ for odd moduli $k, \ell > |M|$. -/
theorem boundingPolygon_evolve_periodicInsertSchedule_eq_of_odd_gt_card (M : Finset (ℤ × ℤ))
    (u₀ : ℤ × ℤ → ℕ) (s : ℕ) {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ)
    (hk : M.card < k) (hℓ : M.card < ℓ) (t : ℕ) :
    boundingPolygon (evolve M (periodicInsertSchedule k s) u₀ t) =
      boundingPolygon (evolve M (periodicInsertSchedule ℓ s) u₀ t) :=
  boundingPolygon_congr_support
    (support_evolve_periodicInsertSchedule_eq_of_odd_gt_card M u₀ s hk_odd hℓ_odd hk hℓ t)

/-- All-time coincidence of the integer lattice envelope $\Lambda_t = P_t \cap \mathbb{Z}^2$ under
$\sigma_{k, s}$ and $\sigma_{\ell, s}$ for odd moduli $k, \ell > |M|$. -/
theorem latticeEnvelope_evolve_periodicInsertSchedule_eq_of_odd_gt_card (M : Finset (ℤ × ℤ))
    (u₀ : ℤ × ℤ → ℕ) (s : ℕ) {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ)
    (hk : M.card < k) (hℓ : M.card < ℓ) (t : ℕ) :
    latticeEnvelope (evolve M (periodicInsertSchedule k s) u₀ t) =
      latticeEnvelope (evolve M (periodicInsertSchedule ℓ s) u₀ t) :=
  latticeEnvelope_congr_support
    (support_evolve_periodicInsertSchedule_eq_of_odd_gt_card M u₀ s hk_odd hℓ_odd hk hℓ t)

/-- **Exact relative-density trajectory coincidence under $\sigma_{k, s}$**: for any finite mask
$M$, initial seed $u_0$, tail length $s$, and odd moduli $k, \ell > |M|$, the relative-density
trajectories $\rho_t$ under $\sigma_{k, s}$ and $\sigma_{\ell, s}$ are identical at all steps
$t \ge 0$. -/
theorem trajDensity_periodicInsertSchedule_eq_of_odd_gt_card (M : Finset (ℤ × ℤ))
    (u₀ : ℤ × ℤ → ℕ) (s : ℕ) {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ)
    (hk : M.card < k) (hℓ : M.card < ℓ) :
    trajDensity M (periodicInsertSchedule k s) u₀ =
      trajDensity M (periodicInsertSchedule ℓ s) u₀ := by
  ext t
  rw [trajDensity_apply, trajDensity_apply]
  exact relativeDensity_congr_support
    (support_evolve_periodicInsertSchedule_eq_of_odd_gt_card M u₀ s hk_odd hℓ_odd hk hℓ t)

/-- Over any evaluation window $W \subseteq \mathbb{N}$ (including $W = \{33, \ldots, 200\}$), the
window mean density $\mu_W$ under $\sigma_{k, s}$ coincides identically across all odd moduli
$k, \ell > |M|$. -/
theorem windowMeanDensity_periodicInsertSchedule_eq_of_odd_gt_card (W : Finset ℕ)
    (M : Finset (ℤ × ℤ)) (u₀ : ℤ × ℤ → ℕ) (s : ℕ) {k ℓ : ℕ}
    (hk_odd : Odd k) (hℓ_odd : Odd ℓ) (hk : M.card < k) (hℓ : M.card < ℓ) :
    windowMeanDensity W (trajDensity M (periodicInsertSchedule k s) u₀) =
      windowMeanDensity W (trajDensity M (periodicInsertSchedule ℓ s) u₀) := by
  rw [trajDensity_periodicInsertSchedule_eq_of_odd_gt_card M u₀ s hk_odd hℓ_odd hk hℓ]

/-- Over any evaluation window $W \subseteq \mathbb{N}$, the sample standard deviation $SD_W$ of
relative density under $\sigma_{k, s}$ coincides identically across all odd moduli
$k, \ell > |M|$. -/
theorem windowDensitySD_periodicInsertSchedule_eq_of_odd_gt_card (W : Finset ℕ)
    (M : Finset (ℤ × ℤ)) (u₀ : ℤ × ℤ → ℕ) (s : ℕ) {k ℓ : ℕ}
    (hk_odd : Odd k) (hℓ_odd : Odd ℓ) (hk : M.card < k) (hℓ : M.card < ℓ) :
    windowDensitySD W (trajDensity M (periodicInsertSchedule k s) u₀) =
      windowDensitySD W (trajDensity M (periodicInsertSchedule ℓ s) u₀) := by
  rw [trajDensity_periodicInsertSchedule_eq_of_odd_gt_card M u₀ s hk_odd hℓ_odd hk hℓ]

/-- Over any evaluation window $W \subseteq \mathbb{N}$, the coefficient of variation $CV_W$ of
relative density under $\sigma_{k, s}$ coincides identically across all odd moduli
$k, \ell > |M|$. -/
theorem windowDensityCV_periodicInsertSchedule_eq_of_odd_gt_card (W : Finset ℕ)
    (M : Finset (ℤ × ℤ)) (u₀ : ℤ × ℤ → ℕ) (s : ℕ) {k ℓ : ℕ}
    (hk_odd : Odd k) (hℓ_odd : Odd ℓ) (hk : M.card < k) (hℓ : M.card < ℓ) :
    windowDensityCV W (trajDensity M (periodicInsertSchedule k s) u₀) =
      windowDensityCV W (trajDensity M (periodicInsertSchedule ℓ s) u₀) := by
  rw [trajDensity_periodicInsertSchedule_eq_of_odd_gt_card M u₀ s hk_odd hℓ_odd hk hℓ]

/-- At every binary phase ($t = 0$ or $(t - 1) \bmod (s + 2) \neq 1$), the active color entropy
$H_t$ under $\sigma_{k, s}$ and $\sigma_{\ell, s}$ coincides for all odd moduli $k, \ell > |M|$. -/
theorem colorEntropy_periodicInsertSchedule_eq_of_odd_gt_card (M : Finset (ℤ × ℤ))
    (u₀ : ℤ × ℤ → ℕ) (s : ℕ) {k ℓ : ℕ} (hk_odd : Odd k) (hℓ_odd : Odd ℓ)
    (hk : M.card < k) (hℓ : M.card < ℓ) {t : ℕ}
    (hbin : t = 0 ∨ (t - 1) % (s + 2) ≠ 1) :
    colorEntropy (periodicInsertSchedule k s t)
        (evolve M (periodicInsertSchedule k s) u₀ t) =
      colorEntropy (periodicInsertSchedule ℓ s t)
        (evolve M (periodicInsertSchedule ℓ s) u₀ t) := by
  have heq := evolve_periodicInsertSchedule_eq_of_odd_gt_card M u₀ s hk_odd hℓ_odd hk hℓ hbin
  have hsched : periodicInsertSchedule k s t = periodicInsertSchedule ℓ s t := by
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [periodicInsertSchedule_def, periodicInsertSchedule_def, periodicSchedule_def,
        periodicSchedule_def]
      simp
    · have hne : (t - 1) % (s + 2) ≠ 1 := hbin.resolve_left ht0
      have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      rw [periodicInsertSchedule_eq_ite k s ht1, periodicInsertSchedule_eq_ite ℓ s ht1,
        ite_eq_right hne, ite_eq_right hne]
  rw [hsched, heq]

/-! ### Threshold Sharpness, Sub-Threshold Ternary Characterization, and Benchmarks -/

private lemma periodicInsertSchedule_step_one (k s : ℕ) :
    periodicInsertSchedule k s 1 = 2 := by
  have h0 : (1 - 1) % (s + 2) ≠ 1 := by simp
  rw [periodicInsertSchedule_eq_ite k s (le_refl 1), ite_eq_right h0]

private lemma periodicInsertSchedule_step_two (k s : ℕ) :
    periodicInsertSchedule k s 2 = k := by
  simpa using periodicInsertSchedule_insertion_step k s 0

private lemma periodicInsertSchedule_step_three (k s : ℕ) :
    periodicInsertSchedule k s 3 = 2 := by
  simpa using periodicInsertSchedule_binary_between k s 0 1 (le_refl 1) (by omega)

private lemma evolve_periodicInsertSchedule_two_eq (M : Finset (ℤ × ℤ)) (k s : ℕ)
    (u₀ : ℤ × ℤ → ℕ) :
    evolve M (periodicInsertSchedule k s) u₀ 2 =
      modularStep M k (modularStep M 2 u₀) := by
  rw [evolve_succ, evolve_succ, evolve_zero, periodicInsertSchedule_step_one,
    periodicInsertSchedule_step_two]

private lemma evolve_periodicInsertSchedule_three_eq (M : Finset (ℤ × ℤ)) (k s : ℕ)
    (u₀ : ℤ × ℤ → ℕ) :
    evolve M (periodicInsertSchedule k s) u₀ 3 =
      modularStep M 2 (modularStep M k (modularStep M 2 u₀)) := by
  rw [evolve_succ, evolve_periodicInsertSchedule_two_eq, periodicInsertSchedule_step_three]

/-- Explicit residue divergence at the insertion step $t = 2$ for `vonNeumannMask` and `pointSeed`:
site $(1, 0)$ takes residue $1$ under $\sigma_{5, s}$ and residue $3$ under $\sigma_{7, s}$. -/
theorem evolve_vonNeumann_pointSeed_two_five_ne_seven (s : ℕ) :
    evolve vonNeumannMask (periodicInsertSchedule 5 s) pointSeed 2 (1, 0) = 1 ∧
      evolve vonNeumannMask (periodicInsertSchedule 7 s) pointSeed 2 (1, 0) = 3 := by
  rw [evolve_periodicInsertSchedule_two_eq, evolve_periodicInsertSchedule_two_eq]
  decide

/-- Non-degenerate divergence-and-recovery witness on `vonNeumannMask` and `pointSeed`: the
trajectories under $\sigma_{5, s}$ and $\sigma_{7, s}$ genuinely diverge at the non-binary insertion
step $t = 2$, recover to the exact same configuration at the binary step $t = 3$, and have nonempty
support at $t = 3$. -/
theorem evolve_vonNeumann_pointSeed_five_seven_divergence_recovery (s : ℕ) :
    evolve vonNeumannMask (periodicInsertSchedule 5 s) pointSeed 2 ≠
        evolve vonNeumannMask (periodicInsertSchedule 7 s) pointSeed 2 ∧
      evolve vonNeumannMask (periodicInsertSchedule 5 s) pointSeed 3 =
        evolve vonNeumannMask (periodicInsertSchedule 7 s) pointSeed 3 ∧
      (Function.support
        (evolve vonNeumannMask (periodicInsertSchedule 5 s) pointSeed 3)).Nonempty := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    obtain ⟨h5, h7⟩ := evolve_vonNeumann_pointSeed_two_five_ne_seven s
    have hcongr := congrFun heq (1, 0)
    rw [h5, h7] at hcongr
    exact absurd hcongr (by decide)
  · have hbin : (3 : ℕ) = 0 ∨ (3 - 1) % (s + 2) ≠ 1 := by
      right
      rcases s with _ | n
      · decide
      · rw [show (3 - 1 : ℕ) = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
        decide
    exact (evolve_five_seven_nine_vonNeumann pointSeed s hbin).1
  · refine ⟨(1, 0), ?_⟩
    rw [Function.mem_support, evolve_periodicInsertSchedule_three_eq]
    decide

/-- **Degree-$4$ threshold sharpness on `vonNeumannMask`**: the sub-threshold ternary schedule
$\sigma_{3, s}$ ($k = 3 < 4 = d_M$) diverges from the higher-odd class $\sigma_{5, s}$ at the
post-insertion binary step $t = 3$ from `pointSeed`. -/
theorem evolve_vonNeumann_pointSeed_three_ne_five (s : ℕ) :
    evolve vonNeumannMask (periodicInsertSchedule 3 s) pointSeed 3 ≠
      evolve vonNeumannMask (periodicInsertSchedule 5 s) pointSeed 3 := by
  intro heq
  have hcongr := congrFun heq (1, 0)
  rw [evolve_periodicInsertSchedule_three_eq, evolve_periodicInsertSchedule_three_eq] at hcongr
  revert hcongr
  decide

/-- **Degree-$4$ threshold sharpness on `diagNeumannMask`**: the sub-threshold ternary schedule
$\sigma_{3, s}$ ($k = 3 < 4 = d_M$) diverges from the higher-odd class $\sigma_{5, s}$ at the
post-insertion binary step $t = 3$ from `pointSeed`. -/
theorem evolve_diagNeumann_pointSeed_three_ne_five (s : ℕ) :
    evolve diagNeumannMask (periodicInsertSchedule 3 s) pointSeed 3 ≠
      evolve diagNeumannMask (periodicInsertSchedule 5 s) pointSeed 3 := by
  intro heq
  have hcongr := congrFun heq (1, 1)
  rw [evolve_periodicInsertSchedule_three_eq, evolve_periodicInsertSchedule_three_eq] at hcongr
  revert hcongr
  decide

/-- **Degree-$8$ threshold sharpness on `mooreMask`**: for the eight-neighbor Moore mask, the odd
modulus $k = 5 < 8 = d_M$ fails to synchronize with $k = 9 > d_M$ at the post-insertion binary step
$t = 3$ from `pointSeed`. -/
theorem evolve_moore_pointSeed_five_ne_nine (s : ℕ) :
    evolve mooreMask (periodicInsertSchedule 5 s) pointSeed 3 ≠
      evolve mooreMask (periodicInsertSchedule 9 s) pointSeed 3 := by
  intro heq
  have hcongr := congrFun heq (2, 2)
  rw [evolve_periodicInsertSchedule_three_eq, evolve_periodicInsertSchedule_three_eq] at hcongr
  revert hcongr
  decide

/-- **Exact sub-threshold ternary parity coincidence characterization**: for any degree-$4$ mask
$M$, binary configuration $u$, and odd modulus $k > 4$, the ternary update $[L_M u]_3$ has the same
pointwise parity as $[L_M u]_k$ across $\mathbb{Z}^2$ if and only if $(L_M u)(p) \in [-3, 2]$ at
every site $p$ (avoiding the boundary values $-4, 3, 4 \in [-4, 4]$). -/
theorem modularStep_three_mod_two_eq_iff_mem_Icc {M : Finset (ℤ × ℤ)} (hM : M.card = 4)
    {u : ℤ × ℤ → ℕ} (hu : IsBinaryConfig u) {k : ℕ} (hk_odd : Odd k) (hk : 4 < k) :
    (∀ p, modularStep M 3 u p % 2 = modularStep M k u p % 2) ↔
      ∀ p, maskLaplacian M u p ∈ Set.Icc (-3) 2 := by
  refine forall_congr' fun p ↦ ?_
  have hmem : maskLaplacian M u p ∈ Set.Icc (-4) 4 := by
    have h := maskLaplacian_mem_Icc_of_isBinaryConfig (M := M) hu p
    rwa [hM] at h
  rcases hmem with ⟨hlo, hhi⟩
  have hk_par : modRep (maskLaplacian M u p) k % 2 =
      if 0 ≤ maskLaplacian M u p then (maskLaplacian M u p % 2).toNat
      else ((maskLaplacian M u p + 1) % 2).toNat :=
    modRep_mod_two_of_odd_of_abs_lt hk_odd (abs_lt.mpr ⟨by omega, by omega⟩)
  rw [modularStep_apply, modularStep_apply, hk_par, Set.mem_Icc]
  generalize maskLaplacian M u p = x at hlo hhi ⊢
  have hx_cases :
      x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  rcases hx_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Concrete sub-threshold ternary coincidence witness: starting from the $2 \times 2$ block
`square2Seed` under `vonNeumannMask`, the binary configuration $u_1$ at $t = 1$ satisfies
$(L_M u_1)(p) \in [-3, 2]$ everywhere, so $\sigma_{3, s}$ and $\sigma_{5, s}$ produce the exact
same configuration across all of $\mathbb{Z}^2$ at step $t = 3$. -/
theorem evolve_vonNeumann_square2Seed_three_eq_five_step_three (s : ℕ) :
    evolve vonNeumannMask (periodicInsertSchedule 3 s) square2Seed 3 =
      evolve vonNeumannMask (periodicInsertSchedule 5 s) square2Seed 3 := by
  rw [evolve_periodicInsertSchedule_three_eq, evolve_periodicInsertSchedule_three_eq]
  let u₁ : ℤ × ℤ → ℕ := modularStep vonNeumannMask 2 square2Seed
  have hu₁_out : ∀ p : ℤ × ℤ, ¬ (-1 ≤ p.1 ∧ p.1 ≤ 2 ∧ -1 ≤ p.2 ∧ p.2 ≤ 2) → u₁ p = 0 := by
    rintro ⟨x, y⟩ hp
    have hp0 : square2Seed (x, y) = 0 := by
      rw [square2Seed_apply]
      split_ifs with hmem
      · rcases hmem with hq | hq | hq | hq <;> simp only [Prod.mk.injEq] at hq <;> omega
      · rfl
    have hN0 : ∀ v ∈ vonNeumannMask, square2Seed ((x, y) + v) = 0 := by
      intro v hv
      rw [mem_vonNeumannMask_iff] at hv
      rw [square2Seed_apply]
      split_ifs with hmem
      · exfalso
        rcases hv with rfl | rfl | rfl | rfl <;>
          rcases hmem with hq | hq | hq | hq <;>
          rw [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hq <;>
          omega
      · rfl
    change modularStep vonNeumannMask 2 square2Seed (x, y) = 0
    rw [modularStep_apply, maskLaplacian_eq_zero_of_outside hp0 hN0, modRep_zero]
  have hbox : ∀ p ∈ Finset.Icc (-2 : ℤ) 3 ×ˢ Finset.Icc (-2 : ℤ) 3,
      -3 ≤ maskLaplacian vonNeumannMask u₁ p ∧ maskLaplacian vonNeumannMask u₁ p ≤ 2 := by
    decide
  have hlap_mem : ∀ p : ℤ × ℤ, maskLaplacian vonNeumannMask u₁ p ∈ Set.Icc (-3) 2 := by
    intro p
    by_cases hp : -2 ≤ p.1 ∧ p.1 ≤ 3 ∧ -2 ≤ p.2 ∧ p.2 ≤ 3
    · have hp_fin : p ∈ Finset.Icc (-2 : ℤ) 3 ×ˢ Finset.Icc (-2 : ℤ) 3 := by
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩
      exact hbox p hp_fin
    · have hp0 : u₁ p = 0 := hu₁_out p (by omega)
      have hN0 : ∀ v ∈ vonNeumannMask, u₁ (p + v) = 0 := by
        intro v hv
        rw [mem_vonNeumannMask_iff] at hv
        refine hu₁_out (p + v) ?_
        rcases hv with rfl | rfl | rfl | rfl <;>
          simp only [Prod.fst_add, Prod.snd_add] <;> omega
      rw [maskLaplacian_eq_zero_of_outside hp0 hN0, Set.mem_Icc]
      omega
  have hmod2 : ∀ p, modularStep vonNeumannMask 3 u₁ p % 2 =
      modularStep vonNeumannMask 5 u₁ p % 2 :=
    (modularStep_three_mod_two_eq_iff_mem_Icc card_vonNeumannMask
      (isBinaryConfig_modularStep_two vonNeumannMask square2Seed)
      (by decide) (by decide)).mpr hlap_mem
  exact modularStep_two_eq_of_mod_two_eq hmod2

end ModularLaplacian
