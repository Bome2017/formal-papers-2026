module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuang Zhong, Masaki Kashima, Yaping Mao,
   "A Solution to the Kohayakawa–Prömel–Rödl Conjecture", arXiv:2610.27478,
   https://arxiv.org/abs/2610.27478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27478.CountingLemmas
public import Papers.arxiv_2610_27478.LabelBalance
public import Papers.arxiv_2610_27478.NonedgeCutNorm
public import Papers.arxiv_2610_27478.ProjectivePlaneHost

import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Polynomial Upper Bound for Off-Diagonal Induced Ramsey Numbers

This module completes the proof of the main induced Ramsey upper bound and the resolution of the
Kohayakawa–Prömel–Rödl problem under standard Lean axioms, following Chuang Zhong, Masaki
Kashima, and Yaping Mao, *"A Solution to the Kohayakawa–Prömel–Rödl Conjecture"*
(`arXiv:2610.27478`).

1. **Realized Desarguesian projective-plane host existence**:
   combines Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) at scale
   `t ^ (30 * k ^ 2)`, the union bound over high-probability label balance
   (`incidenceMeasure_not_isLabelBalanced_le`) and nonedge cut-norm concentration
   (`incidenceMeasure_cutNorm_nonedgeMatrix_gt_le`) on `DesarguesianPlane p`, deterministic
   red-edge density (`inducedEdgeCount_ge_of_isLabelBalanced`), greedy clique-homomorphism
   counting (`homCount_ge_of_local_density`), and nonedge-replacement counting
   (`abs_inducedCount_sub_pow_mul_homCount_le`) to construct an explicit realized host graph on
   `p ^ 2 + p + 1 ≤ 7 * t ^ (60 * k ^ 2)` vertices satisfying `IsInducedRamsey₂` for `(G, H)`.
2. **Unconditional finiteness, attainment, and threshold characterizations**:
   combines the Desarguesian host construction (`2 ≤ k`, `2 ≤ t`) with empty and subsingleton
   target base cases to establish nonemptiness of the defining `sInf` set, attainment on
   `Fin (inducedRamseyNumber G H)`, upward threshold equivalences `inducedRamseyNumber_le_iff` and
   `lt_inducedRamseyNumber_iff`, and the vertex-count lower bound
   `min (Fintype.card W₀) (Fintype.card W₁) ≤ inducedRamseyNumber G H` for all finite graphs.
3. **Main off-diagonal polynomial bound and uniform exponent existence**:
   proves `inducedRamseyNumber G H ≤ 7 * t ^ (60 * k ^ 2) ≤ t ^ (60 * k ^ 2 + 3)` for `k, t ≥ 2`,
   deduces the unconditional bound
   `inducedRamseyNumber G H ≤ (Fintype.card W₁) ^ (60 * (Fintype.card W₀) ^ 2 + 3)` for all finite
   simple graphs `G` and `H` (including `0`- and `1`-vertex boundary cases), derives the
   universe-polymorphic uniform exponent theorem `exists_exponent_inducedRamseyNumber_le_pow` with
   `f(G) = 60 * |V(G)| ^ 2 + 3`, and records the diagonal specialization
   `diagonalInducedRamseyNumber_le`.
4. **Nondegenerate intended-domain benchmark**:
   constructs the 3-vertex path `cherryGraph` on `Fin 3` (`2` edges and `1` nonedge) paired with
   `K_3` (`⊤ : SimpleGraph (Fin 3)`, `3` edges), certifying simultaneously positive edges,
   positive nonedges, and concrete lower and upper bounds
   `3 ≤ inducedRamseyNumber cherryGraph K_3 ≤ 7 * 3 ^ 540 ≤ 3 ^ 543`.

## Main declarations

* `Papers.arxiv_2610_27478.isInducedRamsey₂_hostGraph_of_isLabelBalanced`,
  `Papers.arxiv_2610_27478.exists_desarguesian_hostGraph_isInducedRamsey₂`,
  `Papers.arxiv_2610_27478.exists_fin_isInducedRamsey₂_le_seven_mul_pow`:
  deterministic induced Ramsey verification for label-balanced low-cut-norm hosts and probabilistic
  existence of a realized Desarguesian projective-plane host graph.
* `Papers.arxiv_2610_27478.nonempty_setOf_isInducedRamsey₂`,
  `Papers.arxiv_2610_27478.exists_isInducedRamsey₂_inducedRamseyNumber`,
  `Papers.arxiv_2610_27478.inducedRamseyNumber_le_iff`,
  `Papers.arxiv_2610_27478.lt_inducedRamseyNumber_iff`,
  `Papers.arxiv_2610_27478.min_card_le_inducedRamseyNumber`:
  unconditional finiteness, attainment, threshold characterizations, and vertex lower bound for
  `inducedRamseyNumber`.
* `Papers.arxiv_2610_27478.inducedRamseyNumber_le_seven_mul_pow`,
  `Papers.arxiv_2610_27478.seven_mul_pow_le_pow_add_three`,
  `Papers.arxiv_2610_27478.inducedRamseyNumber_le_pow_add_three`,
  `Papers.arxiv_2610_27478.inducedRamseyNumber_le_of_card_eq`,
  `Papers.arxiv_2610_27478.kohayakawa_promel_rodl_bound`,
  `Papers.arxiv_2610_27478.exists_exponent_inducedRamseyNumber_le_pow`,
  `Papers.arxiv_2610_27478.diagonalInducedRamseyNumber_le`:
  main off-diagonal polynomial induced Ramsey bounds and uniform exponent theorem.
* `Papers.arxiv_2610_27478.cherryGraph`,
  `Papers.arxiv_2610_27478.natCard_cherryGraph_edgeSet`,
  `Papers.arxiv_2610_27478.natCard_cherryGraph_compl_edgeSet`,
  `Papers.arxiv_2610_27478.exists_nondegenerate_inducedRamsey_benchmark`:
  concrete nondegenerate `(P_3, K_3)` benchmark.

## Source correspondence

Corresponds to `ver_final.tex` (`arXiv:2610.27478`):
* Section 1, Conjecture 1 (`\label{con-1}`, lines 163–168) and lines 201–203:
  `kohayakawa_promel_rodl_bound`, `exists_exponent_inducedRamseyNumber_le_pow`.
* Section 1, Theorem 1.1 (`\label{thm:main}`, lines 196–200) and diagonal specialization
  (line 155): `inducedRamseyNumber_le_seven_mul_pow`, `seven_mul_pow_le_pow_add_three`,
  `inducedRamseyNumber_le_pow_add_three`, `inducedRamseyNumber_le_of_card_eq`,
  `diagonalInducedRamseyNumber_le`.
* Section 5 (`\label{sec:main-proof}`, lines 1004–1122):
  `isInducedRamsey₂_hostGraph_of_isLabelBalanced`,
  `exists_desarguesian_hostGraph_isInducedRamsey₂`,
  `exists_fin_isInducedRamsey₂_le_seven_mul_pow`.

## Formalization Notes

None.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2610_27478

/-! ### 1. Realized Desarguesian Projective-Plane Host Existence -/

section DesarguesianHostExistence

private lemma nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private lemma bertrand_desarguesian_prime {k t : ℕ} (ht : 2 ≤ t) :
    ∃ p : ℕ, p.Prime ∧ t ^ (30 * k ^ 2) ≤ p ∧ p ≤ 2 * t ^ (30 * k ^ 2) ∧
      p ^ 2 + p + 1 ≤ 7 * t ^ (60 * k ^ 2) := by
  have hne : t ^ (30 * k ^ 2) ≠ 0 := pow_ne_zero _ (by omega)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (t ^ (30 * k ^ 2)) hne
  have hpos : 1 ≤ t ^ (30 * k ^ 2) := Nat.one_le_pow _ _ (by omega)
  have hsq : (t ^ (30 * k ^ 2)) ^ 2 = t ^ (60 * k ^ 2) := by
    rw [← pow_mul]
    ring_nf
  have hp7 : p ^ 2 + p + 1 ≤ 7 * (t ^ (30 * k ^ 2)) ^ 2 := by nlinarith
  rw [hsq] at hp7
  exact ⟨p, hp, hlt.le, hle, hp7⟩

private lemma desarguesian_param_bounds {k t p : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hp_ge : t ^ (30 * k ^ 2) ≤ p) [Fact p.Prime] :
    512 * t ^ (10 * k + 2) ≤
        Configuration.ProjectivePlane.order (DesarguesianPlane p) (DesarguesianPlane p) ∧
      2 ≤ ((t : ℝ) ^ (12 * k ^ 2))⁻¹ * (Fintype.card (DesarguesianPlane p) : ℝ) ∧
      64 ≤ (((t : ℝ) ^ (12 * k ^ 2))⁻¹) ^ 2 *
        (Configuration.ProjectivePlane.order (DesarguesianPlane p) (DesarguesianPlane p) : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  refine ⟨?_, ?_, ?_⟩
  · rw [order_desarguesianPlane]
    have h512 : 512 ≤ t ^ 9 :=
      (by decide : 512 ≤ 2 ^ 9).trans (Nat.pow_le_pow_left ht 9)
    have hexp1 : 9 + (10 * k + 2) ≤ 30 * k ^ 2 := by nlinarith
    calc
      512 * t ^ (10 * k + 2) ≤ t ^ 9 * t ^ (10 * k + 2) := Nat.mul_le_mul_right _ h512
      _ = t ^ (9 + (10 * k + 2)) := (pow_add t 9 (10 * k + 2)).symm
      _ ≤ t ^ (30 * k ^ 2) := Nat.pow_le_pow_right (by omega) hexp1
      _ ≤ p := hp_ge
  · rw [card_desarguesianPlane]
    have hexp2 : 1 + 12 * k ^ 2 ≤ 30 * k ^ 2 := by nlinarith
    have hnat2 : 2 * t ^ (12 * k ^ 2) ≤ p ^ 2 + p + 1 := by
      calc
        2 * t ^ (12 * k ^ 2) ≤ t ^ 1 * t ^ (12 * k ^ 2) := by
          rw [pow_one]
          exact Nat.mul_le_mul_right _ ht
        _ = t ^ (1 + 12 * k ^ 2) := (pow_add t 1 (12 * k ^ 2)).symm
        _ ≤ t ^ (30 * k ^ 2) := Nat.pow_le_pow_right (by omega) hexp2
        _ ≤ p := hp_ge
        _ ≤ p ^ 2 + p + 1 := by omega
    have hr2 : (2 : ℝ) * (t : ℝ) ^ (12 * k ^ 2) ≤ ((p ^ 2 + p + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat2
    rw [inv_mul_eq_div, le_div_iff₀ (pow_pos ht_pos _)]
    exact hr2
  · rw [order_desarguesianPlane]
    have h64 : 64 ≤ t ^ 6 :=
      (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left ht 6)
    have hexp3 : 6 + 24 * k ^ 2 ≤ 30 * k ^ 2 := by nlinarith
    have hnat3 : 64 * (t ^ (12 * k ^ 2)) ^ 2 ≤ p := by
      calc
        64 * (t ^ (12 * k ^ 2)) ^ 2 = 64 * t ^ (24 * k ^ 2) := by
          rw [← pow_mul]
          ring_nf
        _ ≤ t ^ 6 * t ^ (24 * k ^ 2) := Nat.mul_le_mul_right _ h64
        _ = t ^ (6 + 24 * k ^ 2) := (pow_add t 6 (24 * k ^ 2)).symm
        _ ≤ t ^ (30 * k ^ 2) := Nat.pow_le_pow_right (by omega) hexp3
        _ ≤ p := hp_ge
    have hr3 : (64 : ℝ) * ((t : ℝ) ^ (12 * k ^ 2)) ^ 2 ≤ (p : ℝ) := by
      exact_mod_cast hnat3
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hr3

private lemma exists_balanced_and_cutNorm_le {p k t : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hp_ge : t ^ (30 * k ^ 2) ≤ p) (H' : SimpleGraph (Fin t)) :
    ∃ ω : IncidenceLabeling (DesarguesianPlane p) (DesarguesianPlane p) t,
      IsLabelBalanced (P := DesarguesianPlane p) (L := DesarguesianPlane p) (10 * k) ω ∧
      cutNorm (fun x y ↦
        nonedgeMatrix (hostGraph (P := DesarguesianPlane p) (L := DesarguesianPlane p) H' ω)
          x y - hostSigma H') ≤ ((t : ℝ) ^ (12 * k ^ 2))⁻¹ := by
  let _ : NeZero t := ⟨by omega⟩
  set P := DesarguesianPlane p
  set ε : ℝ := ((t : ℝ) ^ (12 * k ^ 2))⁻¹
  obtain ⟨hp_bal, hεN, hεp⟩ := desarguesian_param_bounds hk ht hp_ge
  let E₁ : Set (IncidenceLabeling P P t) :=
    {ω | ¬ IsLabelBalanced (P := P) (L := P) (10 * k) ω}
  let E₂ : Set (IncidenceLabeling P P t) :=
    {ω | ε < cutNorm (fun x y ↦
      nonedgeMatrix (hostGraph (P := P) (L := P) H' ω) x y - hostSigma H')}
  have hE₁ : (incidenceMeasure P P t).real E₁ ≤ Real.exp (-2 * (Fintype.card P : ℝ)) :=
    incidenceMeasure_not_isLabelBalanced_le (P := P) (L := P) (b := 10 * k) ht hp_bal
  have hE₂ : (incidenceMeasure P P t).real E₂ ≤ 2 * Real.exp (-2 * (Fintype.card P : ℝ)) :=
    incidenceMeasure_cutNorm_nonedgeMatrix_gt_le (P := P) (L := P) H' hεN hεp
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hN_ge : 7 ≤ Fintype.card P := by
    dsimp [P]
    rw [card_desarguesianPlane]
    nlinarith
  have hN_r : (7 : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hN_ge
  have hexp_gt : (3 : ℝ) < Real.exp (2 * (Fintype.card P : ℝ)) := by
    linarith [Real.add_one_le_exp (2 * (Fintype.card P : ℝ))]
  have h3exp_lt : 3 * Real.exp (-2 * (Fintype.card P : ℝ)) < 1 := by
    calc
      3 * Real.exp (-2 * (Fintype.card P : ℝ))
        < Real.exp (2 * (Fintype.card P : ℝ)) * Real.exp (-2 * (Fintype.card P : ℝ)) :=
          mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; simp
  by_contra! hall
  classical
  have huniv : (Set.univ : Set (IncidenceLabeling P P t)) ⊆ E₁ ∪ E₂ := fun ω _ ↦
    if h : IsLabelBalanced (P := P) (L := P) (10 * k) ω then Or.inr (hall ω h) else Or.inl h
  have h1 : (1 : ℝ) ≤ (incidenceMeasure P P t).real (E₁ ∪ E₂) := by
    rw [← probReal_univ (μ := incidenceMeasure P P t)]
    exact measureReal_mono huniv
  have h2 : (incidenceMeasure P P t).real (E₁ ∪ E₂) ≤
      (incidenceMeasure P P t).real E₁ + (incidenceMeasure P P t).real E₂ :=
    measureReal_union_le E₁ E₂
  linarith

/-- Deterministic induced Ramsey verification on any finite projective-plane host graph: if
`2 ≤ |V(G)|`, `2 ≤ t`, the incidence labeling `ω` satisfies `IsLabelBalanced (10 * |V(G)|) ω`,
and the centered nonedge matrix has normalized cut norm at most `t ^ (-12 * |V(G)| ^ 2)`, then
`hostGraph H' ω` satisfies `IsInducedRamsey₂ (hostGraph H' ω) G H'`. -/
theorem isInducedRamsey₂_hostGraph_of_isLabelBalanced
    {P L W₀ : Type*} [Membership P L] [Configuration.ProjectivePlane P L]
    [Fintype P] [Finite L] [Fintype W₀]
    (G : SimpleGraph W₀) (hk : 2 ≤ Fintype.card W₀)
    {t : ℕ} (ht : 2 ≤ t) (H' : SimpleGraph (Fin t))
    {ω : IncidenceLabeling P L t}
    (hbal : IsLabelBalanced (P := P) (L := L) (10 * Fintype.card W₀) ω)
    (hcut : cutNorm (fun x y ↦
      nonedgeMatrix (hostGraph (P := P) (L := L) H' ω) x y - hostSigma H') ≤
        ((t : ℝ) ^ (12 * (Fintype.card W₀) ^ 2))⁻¹) :
    IsInducedRamsey₂ (hostGraph (P := P) (L := L) H' ω) G H' := by
  set Γ := hostGraph (P := P) (L := L) H' ω
  rw [isInducedRamsey₂_iff]
  intro C
  by_cases hblue : HasMonoInducedCopy Γ C 1 H'
  · exact Or.inr hblue
  · refine Or.inl ?_
    set k : ℕ := Fintype.card W₀
    set N : ℕ := Fintype.card P
    set R : SimpleGraph P := C.labelGraph 0
    set ρ : ℝ := ((t : ℝ) ^ 10)⁻¹
    set ε : ℝ := ((t : ℝ) ^ (12 * k ^ 2))⁻¹
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have ht2_r : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hN_pos_nat : 0 < N := by
      dsimp [N]
      rw [Configuration.ProjectivePlane.card_points P L]
      positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
    have hρ0 : 0 < ρ := by positivity
    have hρ1 : ρ ≤ 1 / 2 := by
      dsimp [ρ]
      have h10 : (2 : ℝ) ≤ (t : ℝ) ^ 10 :=
        (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 10).trans (pow_le_pow_left₀ (by norm_num) ht2_r 10)
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h10
    have hρ_le_128 : ρ ≤ 1 / (128 * (t : ℝ) ^ 2) := by
      dsimp [ρ]
      have h8 : (128 : ℝ) ≤ (t : ℝ) ^ 8 :=
        (by norm_num : (128 : ℝ) ≤ (2 : ℝ) ^ 8).trans (pow_le_pow_left₀ (by norm_num) ht2_r 8)
      have h128 : 128 * (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 10 := by
        calc
          128 * (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 8 * (t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
          _ = (t : ℝ) ^ 10 := by rw [← pow_add]
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) h128
    have hdens : ∀ U : Set P, ρ ^ (k - 1) * (N : ℝ) ≤ (U.ncard : ℝ) →
        ρ * (U.ncard : ℝ) ^ 2 ≤ (inducedEdgeCount R U : ℝ) := fun U hU ↦ by
      have hpow_le : ρ ^ k ≤ ρ ^ (k - 1) :=
        pow_le_pow_of_le_one hρ0.le (by linarith) (by omega)
      have hthresh_eq : (N : ℝ) / (t : ℝ) ^ (10 * k) = ρ ^ k * (N : ℝ) := by
        dsimp [ρ]
        rw [inv_pow, ← pow_mul, div_eq_inv_mul]
      have hU_bal : (N : ℝ) / (t : ℝ) ^ (10 * k) ≤ (U.ncard : ℝ) := by
        rw [hthresh_eq]
        exact (mul_le_mul_of_nonneg_right hpow_le hN_pos.le).trans hU
      have hred := inducedEdgeCount_ge_of_isLabelBalanced hbal H' C hblue hU_bal
      have hstep : ρ * (U.ncard : ℝ) ^ 2 ≤ ((U.ncard : ℝ) ^ 2) / (128 * (t : ℝ) ^ 2) := by
        calc
          ρ * (U.ncard : ℝ) ^ 2 ≤ (1 / (128 * (t : ℝ) ^ 2)) * (U.ncard : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hρ_le_128 (sq_nonneg _)
          _ = ((U.ncard : ℝ) ^ 2) / (128 * (t : ℝ) ^ 2) := by ring
      exact hstep.trans hred
    have hhom_raw := homCount_ge_of_local_density G R hk hρ0 hρ1 hdens
    have hρ_k2 : ρ ^ (k ^ 2) = ((t : ℝ) ^ (10 * k ^ 2))⁻¹ := by
      dsimp [ρ]
      rw [inv_pow, ← pow_mul]
    have hhom : ((t : ℝ) ^ (10 * k ^ 2))⁻¹ * (N : ℝ) ^ k ≤ homCount G R := by
      simpa [k, N, hρ_k2] using hhom_raw
    set m : ℕ := Nat.card Gᶜ.edgeSet
    have hm_le_choose : m ≤ k.choose 2 := by
      change Nat.card Gᶜ.edgeSet ≤ (Fintype.card W₀).choose 2
      rw [card_compl_edgeSet_eq_choose_sub G]
      exact Nat.sub_le _ _
    have hchoose_lt : k.choose 2 < k ^ 2 := by
      rw [Nat.choose_two_right]
      have hmul : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
      have hlt2 : k * (k - 1) < k ^ 2 * 2 := by nlinarith
      omega
    have hm_lt_sq : m < k ^ 2 := hm_le_choose.trans_lt hchoose_lt
    have hm_lt_pow : m < t ^ (2 * k ^ 2 - m) := by
      calc
        m < k ^ 2 := hm_lt_sq
        _ < 2 ^ (k ^ 2) := nat_lt_two_pow (k ^ 2)
        _ ≤ t ^ (k ^ 2) := Nat.pow_le_pow_left ht (k ^ 2)
        _ ≤ t ^ (2 * k ^ 2 - m) := Nat.pow_le_pow_right (by omega) (by omega)
    have hnat_mul : m * t ^ (m + 10 * k ^ 2) < t ^ (12 * k ^ 2) := by
      have hpos_pow : 0 < t ^ (m + 10 * k ^ 2) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      calc
        m * t ^ (m + 10 * k ^ 2) < t ^ (2 * k ^ 2 - m) * t ^ (m + 10 * k ^ 2) :=
          Nat.mul_lt_mul_of_pos_right hm_lt_pow hpos_pow
        _ = t ^ ((2 * k ^ 2 - m) + (m + 10 * k ^ 2)) := (pow_add t _ _).symm
        _ = t ^ (12 * k ^ 2) := by congr 1; omega
    have hreal_mul : (m : ℝ) * (t : ℝ) ^ (m + 10 * k ^ 2) < (t : ℝ) ^ (12 * k ^ 2) := by
      exact_mod_cast hnat_mul
    have hcoef_lt : (m : ℝ) * ε < ((t : ℝ) ^ m)⁻¹ * ((t : ℝ) ^ (10 * k ^ 2))⁻¹ := by
      dsimp [ε]
      rw [← mul_inv, ← pow_add, ← div_eq_mul_inv, inv_eq_one_div,
        div_lt_div_iff₀ (pow_pos ht_pos _) (pow_pos ht_pos _), one_mul]
      exact hreal_mul
    have hterm_lt :
        (m : ℝ) * ε * (N : ℝ) ^ k <
          ((t : ℝ) ^ m)⁻¹ * (((t : ℝ) ^ (10 * k ^ 2))⁻¹ * (N : ℝ) ^ k) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hcoef_lt (pow_pos hN_pos k)
    have hσ_pow : ((t : ℝ) ^ m)⁻¹ ≤ (hostSigma H') ^ m := by
      rw [← inv_pow]
      have hσ_ge : ((t : ℝ))⁻¹ ≤ hostSigma H' := by
        rw [inv_eq_one_div]
        exact one_div_le_hostSigma_of_pos (by omega) H'
      exact pow_le_pow_left₀ (by positivity) hσ_ge m
    have hmain_ge :
        ((t : ℝ) ^ m)⁻¹ * (((t : ℝ) ^ (10 * k ^ 2))⁻¹ * (N : ℝ) ^ k) ≤
          (hostSigma H') ^ m * homCount G R :=
      mul_le_mul hσ_pow hhom (by positivity) (pow_nonneg (hostSigma_nonneg H') m)
    have hcount_diff :=
      abs_inducedCount_sub_pow_mul_homCount_le G R Γ (hostSigma_nonneg H') (hostSigma_le_one H')
        hcut
    have hind_ge :
        (hostSigma H') ^ m * homCount G R - (m : ℝ) * ε * (N : ℝ) ^ k ≤ inducedCount G R Γ := by
      have hlow := (abs_sub_le_iff.mp hcount_diff).2
      dsimp [m, ε, N, k] at hlow ⊢
      linarith
    have hind_pos : 0 < inducedCount G R Γ := by linarith
    exact hasMonoInducedCopy_of_inducedCount_pos hind_pos

/-- **Existence of a realized Desarguesian projective-plane induced Ramsey host.**
For finite simple graphs `G` on `k ≥ 2` vertices and `H` on `t ≥ 2` vertices, there exist a prime
`p` with `t ^ (30 * k ^ 2) ≤ p ≤ 2 * t ^ (30 * k ^ 2)` and `p ^ 2 + p + 1 ≤ 7 * t ^ (60 * k ^ 2)`,
a graph `H'` on `Fin t` isomorphic to `H`, and an incidence labeling `ω` of `DesarguesianPlane p`
that is `(10 * k)`-label-balanced, has centered nonedge cut norm at most `t ^ (-12 * k ^ 2)`, and
whose host graph `hostGraph H' ω` satisfies `IsInducedRamsey₂ (hostGraph H' ω) G H`. -/
theorem exists_desarguesian_hostGraph_isInducedRamsey₂ {W₀ W₁ : Type*} [Fintype W₀] [Fintype W₁]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁)
    (hk : 2 ≤ Fintype.card W₀) (ht : 2 ≤ Fintype.card W₁) :
    let k := Fintype.card W₀
    let t := Fintype.card W₁
    ∃ (p : ℕ) (hp : p.Prime),
      have _ : Fact p.Prime := ⟨hp⟩
      t ^ (30 * k ^ 2) ≤ p ∧
        p ≤ 2 * t ^ (30 * k ^ 2) ∧
        p ^ 2 + p + 1 ≤ 7 * t ^ (60 * k ^ 2) ∧
        ∃ (H' : SimpleGraph (Fin t)) (_ : H ≃g H')
          (ω : IncidenceLabeling (DesarguesianPlane p) (DesarguesianPlane p) t),
          IsLabelBalanced (P := DesarguesianPlane p) (L := DesarguesianPlane p) (10 * k) ω ∧
          cutNorm (fun x y ↦
            nonedgeMatrix (hostGraph (P := DesarguesianPlane p) (L := DesarguesianPlane p) H' ω)
              x y - hostSigma H') ≤ ((t : ℝ) ^ (12 * k ^ 2))⁻¹ ∧
          IsInducedRamsey₂
            (hostGraph (P := DesarguesianPlane p) (L := DesarguesianPlane p) H' ω) G H := by
  obtain ⟨p, hp, hp_ge, hp_le, hp7⟩ := bertrand_desarguesian_prime (k := Fintype.card W₀) ht
  let _ : Fact p.Prime := ⟨hp⟩
  let eW₁ : W₁ ≃ Fin (Fintype.card W₁) := Fintype.equivFin W₁
  let H' : SimpleGraph (Fin (Fintype.card W₁)) := H.comap eW₁.symm
  let eH : H ≃g H' := ⟨eW₁, by simp [H']⟩
  obtain ⟨ω, hbal, hcut⟩ := exists_balanced_and_cutNorm_le hk ht hp_ge H'
  have hramsey_H' :
      IsInducedRamsey₂
        (hostGraph (P := DesarguesianPlane p) (L := DesarguesianPlane p) H' ω) G H' :=
    isInducedRamsey₂_hostGraph_of_isLabelBalanced G hk ht H' hbal hcut
  have hramsey :
      IsInducedRamsey₂
        (hostGraph (P := DesarguesianPlane p) (L := DesarguesianPlane p) H' ω) G H :=
    (isInducedRamsey₂_congr SimpleGraph.Iso.refl eH).mpr hramsey_H'
  exact ⟨p, hp, hp_ge, hp_le, hp7, H', eH, ω, hbal, hcut, hramsey⟩

/-- For finite simple graphs `G` and `H` with `2 ≤ |V(G)|` and `2 ≤ |V(H)|`, there exists a host
graph `F` on `Fin n` with `n ≤ 7 * |V(H)| ^ (60 * |V(G)| ^ 2)` satisfying `IsInducedRamsey₂ F G H`.
-/
theorem exists_fin_isInducedRamsey₂_le_seven_mul_pow {W₀ W₁ : Type*} [Fintype W₀] [Fintype W₁]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁)
    (hk : 2 ≤ Fintype.card W₀) (ht : 2 ≤ Fintype.card W₁) :
    ∃ n ≤ 7 * (Fintype.card W₁) ^ (60 * (Fintype.card W₀) ^ 2),
      ∃ F : SimpleGraph (Fin n), IsInducedRamsey₂ F G H := by
  obtain ⟨p, hp, -, -, hp7, H', -, ω, -, -, hramsey⟩ :=
    exists_desarguesian_hostGraph_isInducedRamsey₂ G H hk ht
  let _ : Fact p.Prime := ⟨hp⟩
  let n := Fintype.card (DesarguesianPlane p)
  have hn : n ≤ 7 * (Fintype.card W₁) ^ (60 * (Fintype.card W₀) ^ 2) := by
    dsimp [n]
    rwa [card_desarguesianPlane]
  let e : DesarguesianPlane p ≃ Fin n := Fintype.equivFin (DesarguesianPlane p)
  exact ⟨n, hn, (hostGraph H' ω).comap e.symm,
    (Iso.isInducedRamsey₂_iff ⟨e.symm, Iff.rfl⟩).mpr hramsey⟩

end DesarguesianHostExistence

/-! ### 2. Unconditional Finiteness, Attainment, and Threshold Characterizations -/

section ThresholdAndAttainment

private def extendFinGraph {n N : ℕ} (F : SimpleGraph (Fin n)) : SimpleGraph (Fin N) where
  Adj i j := ∃ (hi : i.1 < n) (hj : j.1 < n), F.Adj ⟨i.1, hi⟩ ⟨j.1, hj⟩
  symm := ⟨fun _ _ ⟨hi, hj, hadj⟩ ↦ ⟨hj, hi, F.adj_symm hadj⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ F.loopless.irrefl _ hadj⟩

private def embeddingExtendFinGraph {n N : ℕ} (hn : n ≤ N) (F : SimpleGraph (Fin n)) :
    F ↪g extendFinGraph (N := N) F where
  toFun := Fin.castLE hn
  inj' := (Fin.castLEEmb hn).injective
  map_rel_iff' := by
    intro i j
    simp only [extendFinGraph]
    exact ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨i.2, j.2, hadj⟩⟩

/-- Unconditional finiteness of two-color induced Ramsey numbers: for any finite simple graphs `G`
and `H`, the set `{n : ℕ | ∃ F : SimpleGraph (Fin n), IsInducedRamsey₂ F G H}` is nonempty. -/
theorem nonempty_setOf_isInducedRamsey₂ {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) :
    {n : ℕ | ∃ F : SimpleGraph (Fin n), IsInducedRamsey₂ F G H}.Nonempty := by
  cases nonempty_fintype W₀
  cases nonempty_fintype W₁
  by_cases hk : Fintype.card W₀ ≤ 1
  · have _ : Subsingleton W₀ := Fintype.card_le_one_iff_subsingleton.mp hk
    exact ⟨1, ⊥, isInducedRamsey₂_of_subsingleton_left (⊥ : SimpleGraph (Fin 1)) G H⟩
  · by_cases ht : Fintype.card W₁ ≤ 1
    · have _ : Subsingleton W₁ := Fintype.card_le_one_iff_subsingleton.mp ht
      exact ⟨1, ⊥, isInducedRamsey₂_of_subsingleton_right (⊥ : SimpleGraph (Fin 1)) G H⟩
    · obtain ⟨n, -, F, hF⟩ :=
        exists_fin_isInducedRamsey₂_le_seven_mul_pow G H (by omega) (by omega)
      exact ⟨n, F, hF⟩

/-- Attainment of `inducedRamseyNumber G H`: for any finite simple graphs `G` and `H`, there exists
a simple graph `F` on `Fin (inducedRamseyNumber G H)` satisfying `IsInducedRamsey₂ F G H`. -/
theorem exists_isInducedRamsey₂_inducedRamseyNumber {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) :
    ∃ F : SimpleGraph (Fin (inducedRamseyNumber G H)), IsInducedRamsey₂ F G H := by
  have h := Nat.sInf_mem (nonempty_setOf_isInducedRamsey₂ G H)
  rwa [← inducedRamseyNumber_def] at h

/-- Upward threshold characterization of `inducedRamseyNumber` for finite simple graphs `G` and `H`:
`inducedRamseyNumber G H ≤ N` if and only if some simple graph `F` on `Fin N` satisfies
`IsInducedRamsey₂ F G H`. -/
theorem inducedRamseyNumber_le_iff {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    {G : SimpleGraph W₀} {H : SimpleGraph W₁} {N : ℕ} :
    inducedRamseyNumber G H ≤ N ↔ ∃ F : SimpleGraph (Fin N), IsInducedRamsey₂ F G H := by
  refine ⟨fun hle ↦ ?_, fun ⟨F, hF⟩ ↦ by rw [inducedRamseyNumber_def]; exact Nat.sInf_le ⟨F, hF⟩⟩
  obtain ⟨F₀, hF₀⟩ := exists_isInducedRamsey₂_inducedRamseyNumber G H
  exact ⟨extendFinGraph F₀, Embedding.isInducedRamsey₂ (embeddingExtendFinGraph hle F₀) hF₀⟩

/-- Strict lower-bound characterization of `inducedRamseyNumber` for finite simple graphs `G` and
`H`: `N < inducedRamseyNumber G H` if and only if no simple graph `F` on `Fin N` satisfies
`IsInducedRamsey₂ F G H`. -/
theorem lt_inducedRamseyNumber_iff {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    {G : SimpleGraph W₀} {H : SimpleGraph W₁} {N : ℕ} :
    N < inducedRamseyNumber G H ↔ ∀ F : SimpleGraph (Fin N), ¬ IsInducedRamsey₂ F G H := by
  rw [← not_le, inducedRamseyNumber_le_iff, not_exists]

/-- Left empty-vertex boundary value: if `W₀` is empty, `inducedRamseyNumber G H = 0`. -/
theorem inducedRamseyNumber_eq_zero_of_isEmpty_left {W₀ W₁ : Type*} [IsEmpty W₀]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) : inducedRamseyNumber G H = 0 := by
  rw [inducedRamseyNumber_def]
  exact Nat.eq_zero_of_le_zero
    (Nat.sInf_le ⟨(⊥ : SimpleGraph (Fin 0)), isInducedRamsey₂_of_isEmpty_left ⊥ G H⟩)

/-- Right empty-vertex boundary value: if `W₁` is empty, `inducedRamseyNumber G H = 0`. -/
theorem inducedRamseyNumber_eq_zero_of_isEmpty_right {W₀ W₁ : Type*} [IsEmpty W₁]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) : inducedRamseyNumber G H = 0 := by
  rw [inducedRamseyNumber_def]
  exact Nat.eq_zero_of_le_zero
    (Nat.sInf_le ⟨(⊥ : SimpleGraph (Fin 0)), isInducedRamsey₂_of_isEmpty_right ⊥ G H⟩)

/-- Left subsingleton boundary bound: if `W₀` has at most one vertex,
`inducedRamseyNumber G H ≤ 1`. -/
theorem inducedRamseyNumber_le_one_of_subsingleton_left {W₀ W₁ : Type*} [Subsingleton W₀]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) : inducedRamseyNumber G H ≤ 1 := by
  rw [inducedRamseyNumber_def]
  exact Nat.sInf_le ⟨(⊥ : SimpleGraph (Fin 1)), isInducedRamsey₂_of_subsingleton_left ⊥ G H⟩

/-- Right subsingleton boundary bound: if `W₁` has at most one vertex,
`inducedRamseyNumber G H ≤ 1`. -/
theorem inducedRamseyNumber_le_one_of_subsingleton_right {W₀ W₁ : Type*} [Subsingleton W₁]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) : inducedRamseyNumber G H ≤ 1 := by
  rw [inducedRamseyNumber_def]
  exact Nat.sInf_le ⟨(⊥ : SimpleGraph (Fin 1)), isInducedRamsey₂_of_subsingleton_right ⊥ G H⟩

/-- General vertex-count lower bound on `inducedRamseyNumber`: for any finite simple graphs `G` on
`W₀` and `H` on `W₁`, `min (Fintype.card W₀) (Fintype.card W₁) ≤ inducedRamseyNumber G H`. -/
theorem min_card_le_inducedRamseyNumber {W₀ W₁ : Type*} [Fintype W₀] [Fintype W₁]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) :
    min (Fintype.card W₀) (Fintype.card W₁) ≤ inducedRamseyNumber G H := by
  obtain ⟨F, hF⟩ := exists_isInducedRamsey₂_inducedRamseyNumber G H
  simpa using min_card_le_card_of_isInducedRamsey₂ hF

/-- Strict positivity of `inducedRamseyNumber` when both finite vertex types `W₀` and `W₁` are
nonempty. -/
theorem inducedRamseyNumber_pos {W₀ W₁ : Type*} [Finite W₀] [Finite W₁] [Nonempty W₀] [Nonempty W₁]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) : 0 < inducedRamseyNumber G H := by
  cases nonempty_fintype W₀
  cases nonempty_fintype W₁
  have hmin : 1 ≤ min (Fintype.card W₀) (Fintype.card W₁) :=
    le_min Fintype.card_pos Fintype.card_pos
  exact hmin.trans (min_card_le_inducedRamseyNumber G H)

end ThresholdAndAttainment

/-! ### 3. Main Off-Diagonal Polynomial Upper Bound and Uniform Exponent Theorem -/

section MainBounds

/-- **Main off-diagonal induced Ramsey upper bound (leading constant `7`).**
For finite simple graphs `G` and `H` with `2 ≤ |V(G)|` and `2 ≤ |V(H)|`,
`inducedRamseyNumber G H ≤ 7 * |V(H)| ^ (60 * |V(G)| ^ 2)`. -/
theorem inducedRamseyNumber_le_seven_mul_pow {W₀ W₁ : Type*} [Fintype W₀] [Fintype W₁]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁)
    (hk : 2 ≤ Fintype.card W₀) (ht : 2 ≤ Fintype.card W₁) :
    inducedRamseyNumber G H ≤ 7 * (Fintype.card W₁) ^ (60 * (Fintype.card W₀) ^ 2) := by
  obtain ⟨n, hn, F, hF⟩ := exists_fin_isInducedRamsey₂_le_seven_mul_pow G H hk ht
  have hle : inducedRamseyNumber G H ≤ n := by
    rw [inducedRamseyNumber_def]
    exact Nat.sInf_le ⟨F, hF⟩
  exact hle.trans hn

/-- Absorption of the leading factor `7` into `+ 3` in the exponent whenever `2 ≤ t`:
`7 * t ^ (60 * k ^ 2) ≤ t ^ (60 * k ^ 2 + 3)`. -/
theorem seven_mul_pow_le_pow_add_three {k t : ℕ} (ht : 2 ≤ t) :
    7 * t ^ (60 * k ^ 2) ≤ t ^ (60 * k ^ 2 + 3) := by
  have h8 : 7 ≤ t ^ 3 := (by decide : 7 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left ht 3)
  calc
    7 * t ^ (60 * k ^ 2) ≤ t ^ 3 * t ^ (60 * k ^ 2) := Nat.mul_le_mul_right _ h8
    _ = t ^ (60 * k ^ 2 + 3) := by rw [pow_add, mul_comm]

/-- Pure-power off-diagonal induced Ramsey upper bound: for `2 ≤ |V(G)|` and `2 ≤ |V(H)|`,
`inducedRamseyNumber G H ≤ |V(H)| ^ (60 * |V(G)| ^ 2 + 3)`. -/
theorem inducedRamseyNumber_le_pow_add_three {W₀ W₁ : Type*} [Fintype W₀] [Fintype W₁]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁)
    (hk : 2 ≤ Fintype.card W₀) (ht : 2 ≤ Fintype.card W₁) :
    inducedRamseyNumber G H ≤ (Fintype.card W₁) ^ (60 * (Fintype.card W₀) ^ 2 + 3) :=
  (inducedRamseyNumber_le_seven_mul_pow G H hk ht).trans (seven_mul_pow_le_pow_add_three ht)

/-- Combined two-step off-diagonal induced Ramsey upper bound in explicit vertex-cardinality
parameters `|V(G)| = k ≥ 2` and `|V(H)| = t ≥ 2`:
`inducedRamseyNumber G H ≤ 7 * t ^ (60 * k ^ 2) ≤ t ^ (60 * k ^ 2 + 3)`. -/
theorem inducedRamseyNumber_le_of_card_eq {W₀ W₁ : Type*} [Fintype W₀] [Fintype W₁]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) {k t : ℕ}
    (hk_eq : Fintype.card W₀ = k) (hk : 2 ≤ k)
    (ht_eq : Fintype.card W₁ = t) (ht : 2 ≤ t) :
    inducedRamseyNumber G H ≤ 7 * t ^ (60 * k ^ 2) ∧
      7 * t ^ (60 * k ^ 2) ≤ t ^ (60 * k ^ 2 + 3) := by
  subst hk_eq ht_eq
  exact ⟨inducedRamseyNumber_le_seven_mul_pow G H hk ht, seven_mul_pow_le_pow_add_three ht⟩

/-- **Unconditional Kohayakawa–Prömel–Rödl polynomial upper bound.**
For arbitrary finite simple graphs `G` and `H` (including empty and single-vertex graphs),
`inducedRamseyNumber G H ≤ |V(H)| ^ (60 * |V(G)| ^ 2 + 3)`. -/
theorem kohayakawa_promel_rodl_bound {W₀ W₁ : Type*} [Fintype W₀] [Fintype W₁]
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) :
    inducedRamseyNumber G H ≤
      (Fintype.card W₁) ^ (60 * (Fintype.card W₀) ^ 2 + 3) := by
  rcases eq_or_ne (Fintype.card W₁) 0 with ht0 | ht_ne0
  · have _ : IsEmpty W₁ := Fintype.card_eq_zero_iff.mp ht0
    rw [inducedRamseyNumber_eq_zero_of_isEmpty_right G H]
    exact Nat.zero_le _
  · rcases eq_or_ne (Fintype.card W₁) 1 with ht1 | ht_ne1
    · have _ : Subsingleton W₁ := Fintype.card_le_one_iff_subsingleton.mp ht1.le
      rw [ht1, one_pow]
      exact inducedRamseyNumber_le_one_of_subsingleton_right G H
    · have ht2 : 2 ≤ Fintype.card W₁ := by omega
      by_cases hk1 : Fintype.card W₀ ≤ 1
      · have _ : Subsingleton W₀ := Fintype.card_le_one_iff_subsingleton.mp hk1
        exact (inducedRamseyNumber_le_one_of_subsingleton_left G H).trans
          (Nat.one_le_pow _ _ (by omega))
      · exact inducedRamseyNumber_le_pow_add_three G H (by omega) ht2

/-- **Uniform polynomial exponent for off-diagonal induced Ramsey numbers.**
For every finite simple graph `G`, there exists a natural number `f` depending only on `G` (namely
`f = 60 * |V(G)| ^ 2 + 3`) such that `inducedRamseyNumber G H ≤ |V(H)| ^ f` holds for every finite
simple graph `H`. -/
theorem exists_exponent_inducedRamseyNumber_le_pow.{u, v} {W₀ : Type u} [Finite W₀]
    (G : SimpleGraph W₀) :
    ∃ f : ℕ, ∀ {W₁ : Type v} [Fintype W₁] (H : SimpleGraph W₁),
      inducedRamseyNumber G H ≤ (Fintype.card W₁) ^ f := by
  cases nonempty_fintype W₀
  exact ⟨60 * (Fintype.card W₀) ^ 2 + 3, fun H ↦ kohayakawa_promel_rodl_bound G H⟩

/-- Diagonal specialization of the Desarguesian projective-plane induced Ramsey bound: for any
finite simple graph `G` with `2 ≤ |V(G)|`,
`diagonalInducedRamseyNumber G ≤ 7 * |V(G)| ^ (60 * |V(G)| ^ 2)`. -/
theorem diagonalInducedRamseyNumber_le {W : Type*} [Fintype W] (G : SimpleGraph W)
    (hk : 2 ≤ Fintype.card W) :
    diagonalInducedRamseyNumber G ≤ 7 * (Fintype.card W) ^ (60 * (Fintype.card W) ^ 2) := by
  rw [diagonalInducedRamseyNumber_def]
  exact inducedRamseyNumber_le_seven_mul_pow G G hk hk

end MainBounds

/-! ### 4. Concrete Nondegenerate Benchmark on `(cherryGraph, K_3)` -/

section Benchmark

/-- The three-vertex path graph `0 - 1 - 2` (a cherry) on `Fin 3`, having two edges `{0, 1}` and
`{1, 2}` and one nonedge `{0, 2}`. -/
@[expose]
def cherryGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := by
    refine ⟨?_⟩
    rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  loopless := by
    refine ⟨?_⟩
    rintro i (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> revert h <;> decide

/-- Adjacency characterization of `cherryGraph`. -/
@[simp, grind =]
theorem cherryGraph_adj {i j : Fin 3} :
    cherryGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := Iff.rfl

/-- Exact edge count of `cherryGraph`: `Nat.card cherryGraph.edgeSet = 2`. -/
theorem natCard_cherryGraph_edgeSet : Nat.card cherryGraph.edgeSet = 2 := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have heq : cherryGraph.edgeFinset = {s(0, 1), s(1, 2)} := by
    ext e
    induction e using Sym2.inductionOn with | hf u v =>
    fin_cases u <;> fin_cases v <;> simp [cherryGraph_adj]
  rw [heq]
  decide

/-- Exact nonedge count of `cherryGraph`: `Nat.card cherryGraphᶜ.edgeSet = 1`. -/
theorem natCard_cherryGraph_compl_edgeSet : Nat.card cherryGraphᶜ.edgeSet = 1 := by
  rw [card_compl_edgeSet_eq_choose_sub, natCard_cherryGraph_edgeSet, Fintype.card_fin]
  decide

/-- Nondegenerate intended-domain benchmark on `(cherryGraph, ⊤ : SimpleGraph (Fin 3))`: both
graphs have `3 ≥ 2` vertices, `cherryGraph` has `2` edges and `1` nonedge (`m = 1`), `K_3` has `3`
edges, and `3 ≤ inducedRamseyNumber cherryGraph K_3 ≤ 7 * 3 ^ 540 ≤ 3 ^ 543`. -/
theorem exists_nondegenerate_inducedRamsey_benchmark :
    2 ≤ Fintype.card (Fin 3) ∧
      (Nat.card cherryGraph.edgeSet = 2 ∧ Nat.card cherryGraphᶜ.edgeSet = 1) ∧
      Nat.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 ∧
      3 ≤ inducedRamseyNumber cherryGraph (⊤ : SimpleGraph (Fin 3)) ∧
      inducedRamseyNumber cherryGraph (⊤ : SimpleGraph (Fin 3)) ≤ 7 * 3 ^ 540 ∧
      7 * 3 ^ 540 ≤ 3 ^ 543 := by
  have htop_edges : Nat.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  refine ⟨by simp, ⟨natCard_cherryGraph_edgeSet, natCard_cherryGraph_compl_edgeSet⟩, htop_edges,
    ?_, ?_, ?_⟩
  · have h := min_card_le_inducedRamseyNumber cherryGraph (⊤ : SimpleGraph (Fin 3))
    rwa [Fintype.card_fin, min_self] at h
  · have h := inducedRamseyNumber_le_seven_mul_pow cherryGraph (⊤ : SimpleGraph (Fin 3))
      (by simp) (by simp)
    rwa [Fintype.card_fin, show 60 * 3 ^ 2 = 540 by norm_num] at h
  · have h := seven_mul_pow_le_pow_add_three (k := 3) (t := 3) (by decide)
    rwa [show 60 * 3 ^ 2 + 3 = 543 by norm_num, show 60 * 3 ^ 2 = 540 by norm_num] at h

end Benchmark

end Papers.arxiv_2610_27478
