module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bui Phuoc Minh, Songpon Sriwongsa, "Quantum
   fractional revival on zero-divisor graphs over $\mathbb{Z}_n$", arXiv:2605.00518,
   https://arxiv.org/abs/2605.00518. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00518.EquitablePartition
public import Papers.arxiv_2605_00518.ZeroDivisorSpectrum
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Perfect State Transfer on Zero-Divisor Graphs over $\mathbb{Z}_n$

This module formalizes Section 4 of Bui Phuoc Minh and Songpon Sriwongsa's *"Quantum fractional
revival on zero-divisor graphs over $\mathbb{Z}_n$"* (`arXiv:2605.00518v1`) under standard Lean
axioms:

1. **Non-existence of PST in $\Gamma(\mathbb{Z}_n)$ (`\label{no-pst-1}`, `\label{no-pst-2}`)**:
   - `not_hasPerfectStateTransfer_of_gcd_ne`: if $|V(\Gamma(\mathbb{Z}_n))| \ge 3$ and
     $\gcd(u, n) \neq \gcd(v, n)$, then $\Gamma(\mathbb{Z}_n)$ admits no perfect state transfer
     between $u$ and $v$.
   - `not_hasPerfectStateTransfer_of_two_lt_totient`: if $d$ is a proper divisor of $n$,
     $u, v \in V_d$, and $\varphi(n / d) > 2$, then $\Gamma(\mathbb{Z}_n)$ admits no perfect state
     transfer between $u$ and $v$.
2. **Explicit graphs and positive PST classification (`\label{has-pst}`)**:
   - `zeroDivisorGraphEightIsoPathGraphThree` ($\Gamma(\mathbb{Z}_8) \simeq P_3$) and
     `zeroDivisorGraphNineIsoPathGraphTwo` ($\Gamma(\mathbb{Z}_9) \simeq P_2$).
   - `hasPerfectStateTransferAt_pathGraph_three_zero_two` (PST on $P_3$ at $\pi / \sqrt{2}$),
     `hasPerfectStateTransferAt_zeroDivisorGraph_eight`,
     `hasPerfectStateTransferAt_zeroDivisorGraph_nine`,
     `hasPerfectStateTransferAt_zeroDivisorGraph_three_mul_prime` (PST on $\Gamma(\mathbb{Z}_{3p})$
     between $p$ and $2p$ at $\pi / \sqrt{2(p - 1)}$ for prime $p \neq 3$), and
     `hasPerfectStateTransfer_zeroDivisorGraph_of_mem`.
3. **Distance partitions, Cartesian products, and Godsil's $\Delta_u = \Delta_v$ counterexample**:
   - `distancePartition` and `quantumWalk_boxProd` ($U_{G_1 \square G_2}(t) = U_{G_1}(t) \otimes
     U_{G_2}(t)$).
   - On $G = P_2 \square K_{1,4}$ with $u = (0, c)$ and $v = (1, c)$:
     `hasPerfectStateTransferAt_boxProd_pathGraph_two_star_four`,
     `hasPerfectStateTransfer_boxProd_pathGraph_two_star_four`,
     `distancePartition_ne_boxProd_pathGraph_two_star_four`,
     `not_exists_equiv_distancePartition_boxProd_pathGraph_two_star_four`, and
     `vertexCep_eq_boxProd_pathGraph_two_star_four`.

## Main declarations

- `not_hasPerfectStateTransfer_of_gcd_ne`, `not_hasPerfectStateTransfer_of_two_lt_totient`.
- `zeroDivisorGraphEightIsoPathGraphThree`, `zeroDivisorGraphNineIsoPathGraphTwo`,
  `hasPerfectStateTransferAt_pathGraph_three_zero_two`,
  `hasPerfectStateTransferAt_zeroDivisorGraph_eight`,
  `hasPerfectStateTransferAt_zeroDivisorGraph_nine`,
  `hasPerfectStateTransferAt_zeroDivisorGraph_three_mul_prime`,
  `hasPerfectStateTransfer_zeroDivisorGraph_of_mem`.
- `distancePartition`, `quantumWalk_boxProd`,
  `hasPerfectStateTransferAt_boxProd_pathGraph_two_star_four`,
  `hasPerfectStateTransfer_boxProd_pathGraph_two_star_four`,
  `distancePartition_ne_boxProd_pathGraph_two_star_four`,
  `not_exists_equiv_distancePartition_boxProd_pathGraph_two_star_four`,
  `vertexCep_eq_boxProd_pathGraph_two_star_four`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.00518v1`):
- Theorem 4.2 (`\label{no-pst-1}`, lines 513–529): `not_hasPerfectStateTransfer_of_gcd_ne`.
- Theorem 4.3 (`\label{no-pst-2}`, lines 531–548):
  `not_hasPerfectStateTransfer_of_two_lt_totient`.
- Theorem 4.6 (`\label{has-pst}`, lines 574–603): `zeroDivisorGraphEightIsoPathGraphThree`,
  `zeroDivisorGraphNineIsoPathGraphTwo`, `hasPerfectStateTransferAt_pathGraph_three_zero_two`,
  `hasPerfectStateTransferAt_zeroDivisorGraph_eight`,
  `hasPerfectStateTransferAt_zeroDivisorGraph_nine`,
  `hasPerfectStateTransferAt_zeroDivisorGraph_three_mul_prime`,
  `hasPerfectStateTransfer_zeroDivisorGraph_of_mem`.
- Remark 4.7 (lines 605–653): `distancePartition`, `quantumWalk_boxProd`,
  `hasPerfectStateTransferAt_boxProd_pathGraph_two_star_four`,
  `hasPerfectStateTransfer_boxProd_pathGraph_two_star_four`,
  `distancePartition_ne_boxProd_pathGraph_two_star_four`,
  `not_exists_equiv_distancePartition_boxProd_pathGraph_two_star_four`,
  `vertexCep_eq_boxProd_pathGraph_two_star_four`.
-/

@[expose] public section

open scoped Kronecker Matrix Topology

namespace Papers.arxiv_2605_00518

/-! ### 1. Non-Existence of PST on `Γ(ℤ_n)` (`\label{no-pst-1}`, `\label{no-pst-2}`) -/

section NoPST

private lemma isEquitableEquiv_of_twin_rel {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : V → V → Prop} (hr : Equivalence r)
    (htwin : ∀ x y, r x y → x ≠ y → ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)) :
    IsEquitableEquiv G r := by
  classical
  refine ⟨hr, fun f hf x y hxy ↦ ?_⟩
  by_cases hxeq : x = y
  · subst hxeq; rfl
  · simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase (Finset.univ.erase x) _
        (Finset.mem_erase.mpr ⟨Ne.symm hxeq, Finset.mem_univ y⟩)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y),
      ← Finset.add_sum_erase (Finset.univ.erase y) _
        (Finset.mem_erase.mpr ⟨hxeq, Finset.mem_univ x⟩)]
    have hdiag_x : G.adjMatrix ℝ x x = 0 := by simp [SimpleGraph.adjMatrix_apply]
    have hdiag_y : G.adjMatrix ℝ y y = 0 := by simp [SimpleGraph.adjMatrix_apply]
    have hxy_adj : G.adjMatrix ℝ x y * f y = G.adjMatrix ℝ y x * f x := by
      rw [G.isSymm_adjMatrix.apply x y, hf x y hxy]
    have herase : (Finset.univ.erase x).erase y = (Finset.univ.erase y).erase x := by
      ext z; simp [and_comm]
    have hrest :
        ∑ z ∈ (Finset.univ.erase x).erase y, G.adjMatrix ℝ x z * f z =
          ∑ z ∈ (Finset.univ.erase y).erase x, G.adjMatrix ℝ y z * f z := by
      rw [← herase]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      simp only [SimpleGraph.adjMatrix_apply, htwin x y hxy hxeq z hzx hzy]
    rw [hdiag_x, hdiag_y, zero_mul, zero_mul, zero_add, zero_add, hxy_adj, hrest]

private def zdgSingletonEquiv (n : ℕ) [NeZero n]
    (u x y : Ring.nonZeroZeroDivisors (ZMod n)) : Prop :=
  x = y ∨ (x ≠ u ∧ y ≠ u ∧ zdgDivisor n x = zdgDivisor n y)

private lemma isEquitableEquiv_zdgSingletonEquiv (n : ℕ) [NeZero n]
    (u : Ring.nonZeroZeroDivisors (ZMod n)) :
    IsEquitableEquiv (SimpleGraph.zeroDivisorGraph (ZMod n)) (zdgSingletonEquiv n u) := by
  refine isEquitableEquiv_of_twin_rel _
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun h ↦ Or.inl h.symm) fun ⟨hx, hy, hg⟩ ↦ Or.inr ⟨hy, hx, hg.symm⟩,
     fun h1 h2 ↦ ?_⟩
    fun x y hxy _ z hzx hzy ↦ ?_
  · rcases h1 with rfl | ⟨hx, hy, hg1⟩
    · exact h2
    · rcases h2 with rfl | ⟨_, hz, hg2⟩
      · exact Or.inr ⟨hx, hy, hg1⟩
      · exact Or.inr ⟨hx, hz, hg1.trans hg2⟩
  · rcases hxy with rfl | ⟨_, _, hg⟩
    · rfl
    · exact (forall_adj_iff_gcd_eq x y).mpr (congrArg Subtype.val hg) z hzx hzy

private lemma zdgSingletonEquiv_le_vertexCep (n : ℕ) [NeZero n]
    (u x y : Ring.nonZeroZeroDivisors (ZMod n)) (h : zdgSingletonEquiv n u x y) :
    (vertexCep (SimpleGraph.zeroDivisorGraph (ZMod n)) u).r x y := by
  refine le_cepSetoid (SimpleGraph.zeroDivisorGraph (ZMod n))
    (fun w ↦ decide (w = u)) (isEquitableEquiv_zdgSingletonEquiv n u) ?_ h
  intro a b hab
  rcases hab with rfl | ⟨ha, hb, _⟩
  · rfl
  · simp [ha, hb]

private lemma exists_other_in_stratum {n : ℕ} [NeZero n]
    {d : properDivisorsFinset n} (hphi : 2 ≤ Nat.totient (n / d.1))
    (u : Ring.nonZeroZeroDivisors (ZMod n)) :
    ∃ w : Ring.nonZeroZeroDivisors (ZMod n), zdgDivisor n w = d ∧ w ≠ u := by
  let S := Finset.univ.filter fun w : Ring.nonZeroZeroDivisors (ZMod n) ↦ zdgDivisor n w = d
  have hcard : 2 ≤ S.card := by
    simpa [S, card_filter_zdgDivisor_eq] using hphi
  have hpos : 0 < (S.erase u).card := by
    have := Finset.card_erase_le (s := S) (a := u)
    by_cases hu : u ∈ S
    · rw [Finset.card_erase_of_mem hu]; omega
    · rw [Finset.erase_eq_of_notMem hu]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  obtain ⟨hwu, hwS⟩ := Finset.mem_erase.mp hw
  exact ⟨w, (Finset.mem_filter.mp hwS).2, hwu⟩

/-- **Theorem 4.2 (`\label{no-pst-1}`)**: if `|V(Γ(ℤ_n))| ≥ 3` and `gcd(u, n) ≠ gcd(v, n)`, then
`Γ(ℤ_n)` admits no perfect state transfer between `u` and `v`. -/
theorem not_hasPerfectStateTransfer_of_gcd_ne {n : ℕ} [NeZero n]
    (_hcard : 3 ≤ Fintype.card (Ring.nonZeroZeroDivisors (ZMod n)))
    {u v : Ring.nonZeroZeroDivisors (ZMod n)}
    (hgcd : Nat.gcd u.1.val n ≠ Nat.gcd v.1.val n) :
    ¬ (SimpleGraph.zeroDivisorGraph (ZMod n)).HasPerfectStateTransfer u v := by
  intro hpst
  have hcep := hasPerfectStateTransfer_vertexCep_eq hpst
  set du := zdgDivisor n u
  set dv := zdgDivisor n v
  have hd_ne : du ≠ dv := fun h ↦ hgcd (congrArg Subtype.val h)
  have hnot_both : ¬ (Nat.totient (n / du.1) = 1 ∧ Nat.totient (n / dv.1) = 1) := by
    rintro ⟨hu1, hv1⟩
    obtain ⟨hdu_dvd, hdu_gt, hdu_lt⟩ := mem_properDivisorsFinset.mp du.2
    obtain ⟨hdv_dvd, hdv_gt, hdv_lt⟩ := mem_properDivisorsFinset.mp dv.2
    have hqu_gt : 1 < n / du.1 := (Nat.lt_div_iff_mul_lt' hdu_dvd 1).mpr (by omega)
    have hqv_gt : 1 < n / dv.1 := (Nat.lt_div_iff_mul_lt' hdv_dvd 1).mpr (by omega)
    rw [Nat.totient_eq_one_iff] at hu1 hv1
    have hqu2 : n / du.1 = 2 := by omega
    have hqv2 : n / dv.1 = 2 := by omega
    have hmul : du.1 * 2 = dv.1 * 2 := by
      calc du.1 * 2 = du.1 * (n / du.1) := by rw [hqu2]
        _ = n := Nat.mul_div_cancel' hdu_dvd
        _ = dv.1 * (n / dv.1) := (Nat.mul_div_cancel' hdv_dvd).symm
        _ = dv.1 * 2 := by rw [hqv2]
    exact hd_ne (Subtype.ext (by omega))
  have hpos_u : 1 ≤ Nat.totient (n / du.1) := by
    obtain ⟨_, _, hlt⟩ := mem_properDivisorsFinset.mp du.2
    exact Nat.totient_pos.mpr (Nat.div_pos (le_of_lt hlt) (by omega))
  have hpos_v : 1 ≤ Nat.totient (n / dv.1) := by
    obtain ⟨_, _, hlt⟩ := mem_properDivisorsFinset.mp dv.2
    exact Nat.totient_pos.mpr (Nat.div_pos (le_of_lt hlt) (by omega))
  by_cases hphi_u : 2 ≤ Nat.totient (n / du.1)
  · obtain ⟨w, hw_div, hwu⟩ := exists_other_in_stratum hphi_u u
    have hwv : w ≠ v := fun h ↦ hd_ne (hw_div.symm.trans (h ▸ rfl))
    have huv : u ≠ v := fun h ↦ hd_ne (by subst h; rfl)
    have hr_v : (vertexCep (SimpleGraph.zeroDivisorGraph (ZMod n)) v).r w u :=
      zdgSingletonEquiv_le_vertexCep n v w u (Or.inr ⟨hwv, huv, hw_div⟩)
    have hr_u : (vertexCep (SimpleGraph.zeroDivisorGraph (ZMod n)) u).r w u := by
      rw [hcep]; exact hr_v
    have hdec := cepSetoid_refines (SimpleGraph.zeroDivisorGraph (ZMod n))
      (fun x ↦ decide (x = u)) hr_u
    exact hwu (by simpa using hdec)
  · have hphi_v : 2 ≤ Nat.totient (n / dv.1) := by omega
    obtain ⟨w, hw_div, hwv⟩ := exists_other_in_stratum hphi_v v
    have hwu : w ≠ u := fun h ↦ hd_ne (by dsimp [du]; rw [← h]; exact hw_div)
    have hvu : v ≠ u := fun h ↦ hd_ne (by subst h; rfl)
    have hr_u : (vertexCep (SimpleGraph.zeroDivisorGraph (ZMod n)) u).r w v :=
      zdgSingletonEquiv_le_vertexCep n u w v (Or.inr ⟨hwu, hvu, hw_div⟩)
    have hr_v : (vertexCep (SimpleGraph.zeroDivisorGraph (ZMod n)) v).r w v := by
      rw [← hcep]; exact hr_u
    have hdec := cepSetoid_refines (SimpleGraph.zeroDivisorGraph (ZMod n))
      (fun x ↦ decide (x = v)) hr_v
    exact hwv (by simpa using hdec)

/-- **Theorem 4.3 (`\label{no-pst-2}`)**: if `d` is a proper divisor of `n`, `u, v ∈ V_d`, and
`φ(n / d) > 2`, then `Γ(ℤ_n)` admits no perfect state transfer between `u` and `v`. -/
theorem not_hasPerfectStateTransfer_of_two_lt_totient {n : ℕ} [NeZero n]
    {d : properDivisorsFinset n} {u v : Ring.nonZeroZeroDivisors (ZMod n)}
    (hu : zdgDivisor n u = d) (hv : zdgDivisor n v = d)
    (hphi : 2 < Nat.totient (n / d.1)) :
    ¬ (SimpleGraph.zeroDivisorGraph (ZMod n)).HasPerfectStateTransfer u v := by
  intro hpst
  have _ := hu
  have hcep := hasPerfectStateTransfer_vertexCep_eq hpst
  let S := Finset.univ.filter fun w : Ring.nonZeroZeroDivisors (ZMod n) ↦ zdgDivisor n w = d
  have hcard : 3 ≤ S.card := by
    have hScard : S.card = Nat.totient (n / d.1) := card_filter_zdgDivisor_eq n d
    omega
  have hpos : 0 < (S \ {u, v}).card := by
    have hsdiff := Finset.le_card_sdiff {u, v} S
    have hpair : ({u, v} : Finset (Ring.nonZeroZeroDivisors (ZMod n))).card ≤ 2 :=
      Finset.card_le_two
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  obtain ⟨hwS, hw_not⟩ := Finset.mem_sdiff.mp hw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
  obtain ⟨hwu, hwv⟩ := hw_not
  have hw_div : zdgDivisor n w = d := (Finset.mem_filter.mp hwS).2
  have hvu : v ≠ u := by
    rw [SimpleGraph.hasPerfectStateTransfer_def] at hpst
    obtain ⟨τ, hτ⟩ := hpst
    rw [SimpleGraph.hasPerfectStateTransferAt_iff_norm_eq_one] at hτ
    exact hτ.1.symm
  have hr_u : (vertexCep (SimpleGraph.zeroDivisorGraph (ZMod n)) u).r w v :=
    zdgSingletonEquiv_le_vertexCep n u w v (Or.inr ⟨hwu, hvu, hw_div.trans hv.symm⟩)
  have hr_v : (vertexCep (SimpleGraph.zeroDivisorGraph (ZMod n)) v).r w v := by
    rw [← hcep]; exact hr_u
  have hdec := cepSetoid_refines (SimpleGraph.zeroDivisorGraph (ZMod n))
    (fun x ↦ decide (x = v)) hr_v
  exact hwv (by simpa using hdec)

end NoPST

/-! ### 2. Explicit Isomorphisms and Positive PST Classification (`\label{has-pst}`) -/

section HasPST

/-- Local decidability of adjacency on `completeBipartiteGraph V W`. -/
local instance instDecidableRelCompleteBipartiteGraphAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj := fun a b ↦
  decidable_of_iff' _ (completeBipartiteGraph_adj V W a b).to_iff

private lemma not_mem_nzzd_of_gcd_eq_one {n : ℕ} [NeZero n] {x : ZMod n}
    (h : Nat.gcd x.val n = 1) : x ∉ Ring.nonZeroZeroDivisors (ZMod n) := fun hx ↦ by
  have := (ZMod.mem_nonZeroZeroDivisors_iff_gcd.mp hx).1
  omega

/-- Explicit graph isomorphism `Γ(ℤ_8) ≃g P_3` mapping `2 ↦ 0`, `4 ↦ 1`, `6 ↦ 2`. -/
def zeroDivisorGraphEightIsoPathGraphThree :
    SimpleGraph.zeroDivisorGraph (ZMod 8) ≃g SimpleGraph.pathGraph 3 :=
  SimpleGraph.Iso.symm
    { toFun := fun
        | 0 => ⟨2, by decide⟩
        | 1 => ⟨4, by decide⟩
        | 2 => ⟨6, by decide⟩
      invFun := fun x ↦ if x.1 = 2 then 0 else if x.1 = 4 then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun ⟨x, hx⟩ ↦ by
        fin_cases x <;>
          first
          | rfl
          | exact absurd hx (fun h ↦ h.1 rfl)
          | exact absurd hx (not_mem_nzzd_of_gcd_eq_one (by decide))
      map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide }

/-- Explicit graph isomorphism `Γ(ℤ_9) ≃g P_2` mapping `3 ↦ 0`, `6 ↦ 1`. -/
def zeroDivisorGraphNineIsoPathGraphTwo :
    SimpleGraph.zeroDivisorGraph (ZMod 9) ≃g SimpleGraph.pathGraph 2 :=
  SimpleGraph.Iso.symm
    { toFun := fun
        | 0 => ⟨3, by decide⟩
        | 1 => ⟨6, by decide⟩
      invFun := fun x ↦ if x.1 = 3 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun ⟨x, hx⟩ ↦ by
        fin_cases x <;>
          first
          | rfl
          | exact absurd hx (fun h ↦ h.1 rfl)
          | exact absurd hx (not_mem_nzzd_of_gcd_eq_one (by decide))
      map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide }

private lemma adjMatrix_pathGraph_three_cube :
    ((SimpleGraph.pathGraph 3).adjMatrix ℂ) ^ 3 =
      (2 : ℂ) • (SimpleGraph.pathGraph 3).adjMatrix ℂ := by
  rw [pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul,
        SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj, Fin.val_zero, Fin.val_one,
        Fin.val_two]
      norm_num

private lemma adjMatrix_pathGraph_three_pow_odd (k : ℕ) :
    ((SimpleGraph.pathGraph 3).adjMatrix ℂ) ^ (2 * k + 1) =
      (2 : ℂ) ^ k • (SimpleGraph.pathGraph 3).adjMatrix ℂ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ((SimpleGraph.pathGraph 3).adjMatrix ℂ) ^ (2 * (k + 1) + 1)
          = ((SimpleGraph.pathGraph 3).adjMatrix ℂ) ^ (2 * k + 1) *
              ((SimpleGraph.pathGraph 3).adjMatrix ℂ) ^ 2 := by
            rw [← pow_add]; ring_nf
      _ = ((2 : ℂ) ^ k • (SimpleGraph.pathGraph 3).adjMatrix ℂ) *
            ((SimpleGraph.pathGraph 3).adjMatrix ℂ) ^ 2 := by rw [ih]
      _ = (2 : ℂ) ^ k • ((SimpleGraph.pathGraph 3).adjMatrix ℂ) ^ 3 := by
            rw [Matrix.smul_mul, ← pow_succ']
      _ = (2 : ℂ) ^ (k + 1) • (SimpleGraph.pathGraph 3).adjMatrix ℂ := by
            rw [adjMatrix_pathGraph_three_cube, smul_smul, pow_succ]

private lemma adjMatrix_pathGraph_three_pow_even_succ (k : ℕ) :
    ((SimpleGraph.pathGraph 3).adjMatrix ℂ) ^ (2 * k + 2) =
      (2 : ℂ) ^ k • ((SimpleGraph.pathGraph 3).adjMatrix ℂ) ^ 2 := by
  calc
    ((SimpleGraph.pathGraph 3).adjMatrix ℂ) ^ (2 * k + 2)
        = ((SimpleGraph.pathGraph 3).adjMatrix ℂ) ^ (2 * k + 1) *
            (SimpleGraph.pathGraph 3).adjMatrix ℂ := by rw [pow_succ]
    _ = ((2 : ℂ) ^ k • (SimpleGraph.pathGraph 3).adjMatrix ℂ) *
          (SimpleGraph.pathGraph 3).adjMatrix ℂ := by rw [adjMatrix_pathGraph_three_pow_odd]
    _ = (2 : ℂ) ^ k • ((SimpleGraph.pathGraph 3).adjMatrix ℂ) ^ 2 := by
          rw [Matrix.smul_mul, pow_two]

private lemma adjMatrix_pathGraph_three_zero_two :
    (SimpleGraph.pathGraph 3).adjMatrix ℂ 0 2 = 0 := by
  simp [SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]

private lemma adjMatrix_pathGraph_three_sq_zero_two :
    (((SimpleGraph.pathGraph 3).adjMatrix ℂ) ^ 2) 0 2 = 1 := by
  simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply,
    SimpleGraph.pathGraph_adj]

private lemma matrix_three_exp_zero_two_aux (A : Matrix (Fin 3) (Fin 3) ℂ) (c w : ℂ)
    (hA02 : A 0 2 = 0) (hA2_02 : (A ^ 2) 0 2 = 1)
    (hA_odd : ∀ k : ℕ, A ^ (2 * k + 1) = (2 : ℂ) ^ k • A)
    (hA_even : ∀ k : ℕ, A ^ (2 * k + 2) = (2 : ℂ) ^ k • A ^ 2)
    (hw_sq : w ^ 2 = c ^ 2 * 2)
    (hexpW : NormedSpace.exp w + NormedSpace.exp (-w) = -2) :
    NormedSpace.exp (c • A) 0 2 = -1 := by
  obtain ⟨E, hE⟩ : ∃ E : ℂ, NormedSpace.exp (c • A) 0 2 = E := ⟨_, rfl⟩
  rw [hE]
  have hsumA : Summable (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • (c • A) ^ m) :=
    open scoped Matrix.Norms.Operator in NormedSpace.expSeries_summable' (𝕂 := ℚ) (c • A)
  have heval_entry : HasSum (fun m : ℕ ↦ ((m.factorial : ℚ)⁻¹ • (c • A) ^ m) 0 2) E := by
    rw [← hE, NormedSpace.exp_eq_tsum_rat]
    exact hsumA.hasSum.map
      ({ toFun := fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 2,
         map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : Matrix (Fin 3) (Fin 3) ℂ →+ ℂ)
      ((continuous_apply (2 : Fin 3)).comp (continuous_apply (0 : Fin 3)))
  have hsumW1 : Summable (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • w ^ m) :=
    NormedSpace.expSeries_summable' (𝕂 := ℚ) w
  have hsumW2 : Summable (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • (-w) ^ m) :=
    NormedSpace.expSeries_summable' (𝕂 := ℚ) (-w)
  have hsumW : HasSum
      (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • (w ^ m + (-w) ^ m)) (-2) := by
    have h := hsumW1.hasSum.add hsumW2.hasSum
    rw [NormedSpace.exp_eq_tsum_rat] at hexpW
    rw [hexpW] at h
    convert h using 1
    ext m
    exact smul_add _ _ _
  have hinner_eq : ∀ k : ℕ,
      w ^ (k + 1) + (-w) ^ (k + 1) = 4 * ((c • A) ^ (k + 1)) 0 2 := by
    intro k
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hodd : Odd (j + j + 1) := ⟨j, by omega⟩
      rw [hodd.neg_pow, add_neg_cancel, show j + j + 1 = 2 * j + 1 by omega,
        smul_pow, Matrix.smul_apply, hA_odd]
      simp [hA02]
    · have heven : Even (2 * j + 1 + 1) := ⟨j + 1, by omega⟩
      rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, heven.neg_pow, ← two_mul,
        smul_pow, Matrix.smul_apply, hA_even]
      simp only [Matrix.smul_apply, hA2_02, smul_eq_mul, mul_one]
      calc
        2 * w ^ (2 * j + 2) = 2 * (w ^ 2 * (w ^ 2) ^ j) := by ring
        _ = 2 * ((c ^ 2 * 2) * (c ^ 2 * 2) ^ j) := by rw [hw_sq]
        _ = 4 * (c ^ (2 * j + 2) * (2 : ℂ) ^ j) := by ring
  have hdiff : HasSum
      (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • (w ^ m + (-w) ^ m) -
        4 * (((m.factorial : ℚ)⁻¹ • (c • A) ^ m) 0 2)) 2 := by
    have hsingle : HasSum (Pi.single (0 : ℕ) (2 : ℂ)) 2 := hasSum_single 0 fun m hm ↦ by
      simp [Pi.single_eq_of_ne hm]
    convert hsingle using 1
    ext m
    rcases m with _ | k
    · norm_num
    · simp only [Pi.single_eq_of_ne (Nat.succ_ne_zero k)]
      rw [hinner_eq k, ← smul_eq_mul, smul_comm, Matrix.smul_apply, smul_eq_mul, sub_self]
  have hsumA4_val : HasSum
      (fun m : ℕ ↦ 4 * (((m.factorial : ℚ)⁻¹ • (c • A) ^ m) 0 2)) (-4) := by
    have hsub := hsumW.sub hdiff
    convert hsub using 1
    · ext m; ring
    · norm_num
  have hsumA4 : HasSum
      (fun m : ℕ ↦ 4 * (((m.factorial : ℚ)⁻¹ • (c • A) ^ m) 0 2)) (4 * E) := by
    convert heval_entry.const_smul (4 : ℂ) using 1
  have heq4 : 4 * E = -4 := hsumA4.unique hsumA4_val
  linear_combination heq4 / 4

private lemma exp_pathGraph_three_zero_two :
    NormedSpace.exp
      ((-Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ)) •
        (SimpleGraph.pathGraph 3).adjMatrix ℂ) 0 2 = -1 := by
  refine matrix_three_exp_zero_two_aux ((SimpleGraph.pathGraph 3).adjMatrix ℂ) _
    (Complex.I * (Real.pi : ℂ)) adjMatrix_pathGraph_three_zero_two
    adjMatrix_pathGraph_three_sq_zero_two adjMatrix_pathGraph_three_pow_odd
    adjMatrix_pathGraph_three_pow_even_succ ?_ ?_
  · have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    calc
      (Complex.I * (Real.pi : ℂ)) ^ 2 = Complex.I ^ 2 * (Real.pi : ℂ) ^ 2 := by ring
      _ = -(Real.pi : ℂ) ^ 2 := by rw [hI]; ring
      _ = (-Complex.I * ((Real.pi : ℂ) / (Real.sqrt 2 : ℂ))) ^ 2 *
            ((Real.sqrt 2 : ℂ) ^ 2) := by
          rw [mul_pow, div_pow, neg_sq, hI]; field_simp
      _ = (-Complex.I * ((Real.pi : ℂ) / (Real.sqrt 2 : ℂ))) ^ 2 * 2 := by rw [hsqrt]
  · rw [← Complex.exp_eq_exp_ℂ, Complex.exp_neg,
      show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
    norm_num

/-- **PST on `pathGraph 3`**: `P_3` admits perfect state transfer between `0` and `2` at time
`τ = π / √2`. -/
theorem hasPerfectStateTransferAt_pathGraph_three_zero_two :
    (SimpleGraph.pathGraph 3).HasPerfectStateTransferAt 0 2 (Real.pi / Real.sqrt 2) := by
  rw [(SimpleGraph.pathGraph 3).hasPerfectStateTransferAt_iff_norm_eq_one]
  refine ⟨by decide, by positivity, ?_⟩
  have hrev : (SimpleGraph.pathGraph 3).quantumWalk (-(Real.pi / Real.sqrt 2)) 0 2 =
      star ((SimpleGraph.pathGraph 3).quantumWalk (Real.pi / Real.sqrt 2) 0 2) := by
    have hc := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 2)
      ((SimpleGraph.pathGraph 3).quantumWalk_conjTranspose (Real.pi / Real.sqrt 2))
    simpa [Matrix.conjTranspose_apply,
      (SimpleGraph.pathGraph 3).quantumWalk_apply_comm (Real.pi / Real.sqrt 2) 2 0] using hc.symm
  have hneg : (SimpleGraph.pathGraph 3).quantumWalk (-(Real.pi / Real.sqrt 2)) 0 2 = -1 := by
    rw [SimpleGraph.quantumWalk_def, Complex.ofReal_neg, mul_neg, ← neg_mul]
    exact exp_pathGraph_three_zero_two
  rw [← norm_star, ← hrev, hneg, norm_neg, norm_one]

/-- **Theorem 4.5 (`n = 8`, `\label{has-pst}`)**: `Γ(ℤ_8)` admits PST between `2` and `6` at time
`τ = π / √2`. -/
theorem hasPerfectStateTransferAt_zeroDivisorGraph_eight :
    (SimpleGraph.zeroDivisorGraph (ZMod 8)).HasPerfectStateTransferAt
      ⟨(2 : ZMod 8), by decide⟩ ⟨(6 : ZMod 8), by decide⟩ (Real.pi / Real.sqrt 2) := by
  rw [← zeroDivisorGraphEightIsoPathGraphThree.hasPerfectStateTransferAt_iff]
  exact hasPerfectStateTransferAt_pathGraph_three_zero_two

/-- **Theorem 4.5 (`n = 9`, `\label{has-pst}`)**: `Γ(ℤ_9)` admits PST between `3` and `6` at time
`τ = π / 2`. -/
theorem hasPerfectStateTransferAt_zeroDivisorGraph_nine :
    (SimpleGraph.zeroDivisorGraph (ZMod 9)).HasPerfectStateTransferAt
      ⟨(3 : ZMod 9), by decide⟩ ⟨(6 : ZMod 9), by decide⟩ (Real.pi / 2) := by
  rw [← zeroDivisorGraphNineIsoPathGraphTwo.hasPerfectStateTransferAt_iff]
  exact SimpleGraph.hasPerfectStateTransferAt_pathGraph_two

/-- For any prime `p`, `(p : ZMod (3 * p))` is a nonzero zero divisor of `ZMod (3 * p)`. -/
theorem prime_mem_nonZeroZeroDivisors_three_mul {p : ℕ} (hp : p.Prime) :
    (p : ZMod (3 * p)) ∈ Ring.nonZeroZeroDivisors (ZMod (3 * p)) := by
  have : NeZero (3 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
  exact ZMod.natCast_mem_nonZeroZeroDivisors (dvd_mul_left p 3) hp.one_lt
    (by nlinarith [hp.two_le])

/-- For any prime `p`, `((2 * p : ℕ) : ZMod (3 * p))` is a nonzero zero divisor of `ZMod (3 * p)`.
-/
theorem two_mul_prime_mem_nonZeroZeroDivisors_three_mul {p : ℕ} (hp : p.Prime) :
    ((2 * p : ℕ) : ZMod (3 * p)) ∈ Ring.nonZeroZeroDivisors (ZMod (3 * p)) := by
  have : NeZero (3 * p) := ⟨mul_ne_zero (by decide) hp.ne_zero⟩
  rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd,
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right (by decide) hp.pos),
    show 3 * p = p * 3 by ring, show 2 * p = p * 2 by ring, Nat.gcd_mul_left,
    show Nat.gcd 2 3 = 1 by decide, mul_one]
  exact ⟨hp.one_lt, by nlinarith [hp.two_le]⟩

private def bipThreeCellPartition (m : ℕ) : Fin m ⊕ Fin 2 → Fin 3
  | .inr 0 => 0
  | .inl _ => 1
  | .inr 1 => 2

private lemma bipThreeCellPartition_surjective {m : ℕ} (hm : 0 < m) :
    Function.Surjective (bipThreeCellPartition m)
  | 0 => ⟨.inr 0, rfl⟩
  | 1 => ⟨.inl ⟨0, hm⟩, rfl⟩
  | 2 => ⟨.inr 1, rfl⟩

private def bipThreeCellQuotient (m : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun
    | 0, 1 | 2, 1 => (m : ℝ)
    | 1, 0 | 1, 2 => 1
    | _, _ => 0

private lemma isEquitablePartition_bipThreeCellPartition (m : ℕ) :
    Matrix.IsEquitablePartition (bipThreeCellPartition m) (bipThreeCellQuotient m)
      ((completeBipartiteGraph (Fin m) (Fin 2)).adjMatrix ℝ) := by
  have hcell0 :
      (Finset.univ.filter fun w : Fin m ⊕ Fin 2 ↦ bipThreeCellPartition m w = 0) = {.inr 0} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases w with a | k <;> [skip; fin_cases k] <;> simp [bipThreeCellPartition]
  have hcell1 :
      (Finset.univ.filter fun w : Fin m ⊕ Fin 2 ↦ bipThreeCellPartition m w = 1) =
        Finset.univ.image Sum.inl := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rcases w with a | k <;> [skip; fin_cases k] <;> simp [bipThreeCellPartition]
  have hcell2 :
      (Finset.univ.filter fun w : Fin m ⊕ Fin 2 ↦ bipThreeCellPartition m w = 2) = {.inr 1} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases w with a | k <;> [skip; fin_cases k] <;> simp [bipThreeCellPartition]
  intro u b
  rcases u with i | j
  · match b with
    | 0 =>
      rw [hcell0, Finset.sum_singleton]
      simp [SimpleGraph.adjMatrix_apply, bipThreeCellPartition, bipThreeCellQuotient]
    | 1 =>
      rw [hcell1, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
      simp [SimpleGraph.adjMatrix_apply, bipThreeCellPartition, bipThreeCellQuotient]
    | 2 =>
      rw [hcell2, Finset.sum_singleton]
      simp [SimpleGraph.adjMatrix_apply, bipThreeCellPartition, bipThreeCellQuotient]
  · fin_cases j <;> match b with
    | 0 =>
      rw [hcell0, Finset.sum_singleton]
      simp [SimpleGraph.adjMatrix_apply, completeBipartiteGraph_adj,
        bipThreeCellPartition, bipThreeCellQuotient]
    | 1 =>
      rw [hcell1, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
      simp [SimpleGraph.adjMatrix_apply, completeBipartiteGraph_adj,
        bipThreeCellPartition, bipThreeCellQuotient]
    | 2 =>
      rw [hcell2, Finset.sum_singleton]
      simp [SimpleGraph.adjMatrix_apply, completeBipartiteGraph_adj,
        bipThreeCellPartition, bipThreeCellQuotient]

private lemma symmetrizedEquitableQuotient_bipThreeCell {m : ℕ} (hm : 0 < m) :
    Matrix.symmetrizedEquitableQuotient (bipThreeCellPartition m) (bipThreeCellQuotient m) =
      Real.sqrt (m : ℝ) • (SimpleGraph.pathGraph 3).adjMatrix ℝ := by
  ext i j
  rw [symmetrizedEquitableQuotient_apply_eq_sqrt_mul (bipThreeCellPartition_surjective hm)
    (isEquitablePartition_bipThreeCellPartition m)]
  fin_cases i <;> fin_cases j <;>
    simp [bipThreeCellQuotient, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]

/-- **Theorem 4.5 (`n = 3p`, `\label{has-pst}`)**: for any prime `p ≠ 3`, `Γ(ℤ_{3p})` admits
perfect state transfer between `p` and `2p` at time `τ = π / √(2(p - 1))`. -/
theorem hasPerfectStateTransferAt_zeroDivisorGraph_three_mul_prime {p : ℕ} [NeZero (3 * p)]
    (hp : p.Prime) (hp3 : p ≠ 3) :
    (SimpleGraph.zeroDivisorGraph (ZMod (3 * p))).HasPerfectStateTransferAt
      ⟨(p : ZMod (3 * p)), prime_mem_nonZeroZeroDivisors_three_mul hp⟩
      ⟨((2 * p : ℕ) : ZMod (3 * p)), two_mul_prime_mem_nonZeroZeroDivisors_three_mul hp⟩
      (Real.pi / Real.sqrt (2 * ((p : ℝ) - 1))) := by
  let e := SimpleGraph.zeroDivisorGraphSemiprimeIso Nat.prime_three hp (Ne.symm hp3)
  have hu_symm : e.symm (.inr (0 : Fin (3 - 1))) =
      ⟨(p : ZMod (3 * p)), prime_mem_nonZeroZeroDivisors_three_mul hp⟩ := by
    apply Subtype.ext
    dsimp [e]
    rw [SimpleGraph.zeroDivisorGraphSemiprimeIso_symm_inr]
    simp
  have hv_symm : e.symm (.inr (1 : Fin (3 - 1))) =
      ⟨((2 * p : ℕ) : ZMod (3 * p)), two_mul_prime_mem_nonZeroZeroDivisors_three_mul hp⟩ := by
    apply Subtype.ext
    dsimp [e]
    rw [SimpleGraph.zeroDivisorGraphSemiprimeIso_symm_inr]
    simp only [Fin.val_one, Nat.reduceAdd, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_comm (p : ZMod (3 * p)) 2
  have hu : e ⟨(p : ZMod (3 * p)), prime_mem_nonZeroZeroDivisors_three_mul hp⟩ =
      (.inr (0 : Fin (3 - 1))) := by
    rw [← hu_symm]
    exact e.right_inv (.inr (0 : Fin (3 - 1)))
  have hv : e ⟨((2 * p : ℕ) : ZMod (3 * p)),
      two_mul_prime_mem_nonZeroZeroDivisors_three_mul hp⟩ = (.inr (1 : Fin (3 - 1))) := by
    rw [← hv_symm]
    exact e.right_inv (.inr (1 : Fin (3 - 1)))
  rw [← e.hasPerfectStateTransferAt_iff, hu, hv]
  let H := completeBipartiteGraph (Fin (p - 1)) (Fin 2)
  let τ : ℝ := Real.pi / Real.sqrt (2 * ((p : ℝ) - 1))
  change H.HasPerfectStateTransferAt (.inr 0) (.inr 1) τ
  have hm : 0 < p - 1 := by have := hp.two_le; omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hτ_pos : 0 < τ := div_pos Real.pi_pos (Real.sqrt_pos.mpr (by linarith))
  have hsing0 : ∀ w : Fin (p - 1) ⊕ Fin 2,
      bipThreeCellPartition (p - 1) w = bipThreeCellPartition (p - 1) (.inr 0) →
        w = .inr 0 := by
    intro w hw
    rcases w with a | k <;> [skip; fin_cases k] <;> simp [bipThreeCellPartition] at hw ⊢
  have hsing1 : ∀ w : Fin (p - 1) ⊕ Fin 2,
      bipThreeCellPartition (p - 1) w = bipThreeCellPartition (p - 1) (.inr 1) →
        w = .inr 1 := by
    intro w hw
    rcases w with a | k <;> [skip; fin_cases k] <;> simp [bipThreeCellPartition] at hw ⊢
  rw [H.hasPerfectStateTransferAt_iff_norm_eq_one]
  refine ⟨by simp, hτ_pos, ?_⟩
  have hrev : H.quantumWalk (-τ) (.inr 0) (.inr 1) = star (H.quantumWalk τ (.inr 0) (.inr 1)) := by
    have hc := congrArg (fun M : Matrix (Fin (p - 1) ⊕ Fin 2) (Fin (p - 1) ⊕ Fin 2) ℂ ↦
      M (.inr 0) (.inr 1)) (H.quantumWalk_conjTranspose τ)
    simpa [Matrix.conjTranspose_apply, H.quantumWalk_apply_comm τ (.inr 1) (.inr 0)] using hc.symm
  have hwalk := quantumWalk_neg_apply_eq_exp_symmetrizedEquitableQuotient
    (bipThreeCellPartition_surjective hm) (isEquitablePartition_bipThreeCellPartition (p - 1))
    hsing0 hsing1 τ
  rw [symmetrizedEquitableQuotient_bipThreeCell hm] at hwalk
  simp only [bipThreeCellPartition] at hwalk
  have hp_sub : (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hsqrt_ne : (Real.sqrt ((p : ℝ) - 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp_pos).ne'
  have hmat :
      (-Complex.I * (τ : ℂ)) •
          ((Real.sqrt ((p - 1 : ℕ) : ℝ) • (SimpleGraph.pathGraph 3).adjMatrix ℝ).map
            Complex.ofRealHom) =
        (-Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ)) •
          (SimpleGraph.pathGraph 3).adjMatrix ℂ := by
    have hmap :
        ((Real.sqrt ((p - 1 : ℕ) : ℝ) • (SimpleGraph.pathGraph 3).adjMatrix ℝ).map
          Complex.ofRealHom) =
          (Real.sqrt ((p : ℝ) - 1) : ℂ) • (SimpleGraph.pathGraph 3).adjMatrix ℂ := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
        Complex.ofRealHom_eq_coe, smul_eq_mul, hp_sub]
      split_ifs <;> simp
    rw [hmap, smul_smul]
    congr 1
    dsimp [τ]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    field_simp [hsqrt_ne]
  rw [hmat, exp_pathGraph_three_zero_two] at hwalk
  rw [← norm_star, ← hrev, hwalk, norm_neg, norm_one]

/-- **Theorem 4.5 (`\label{has-pst}`)**: `Γ(ℤ_n)` admits perfect state transfer whenever `n = 8`,
`n = 9`, or `n = 3p` with `p ≠ 3` prime. -/
theorem hasPerfectStateTransfer_zeroDivisorGraph_of_mem {n : ℕ} [NeZero n]
    (hn : n = 8 ∨ n = 9 ∨ ∃ p, p.Prime ∧ p ≠ 3 ∧ n = 3 * p) :
    ∃ u v : Ring.nonZeroZeroDivisors (ZMod n),
      (SimpleGraph.zeroDivisorGraph (ZMod n)).HasPerfectStateTransfer u v := by
  rcases hn with rfl | rfl | ⟨p, hp, hp3, rfl⟩
  · refine ⟨⟨(2 : ZMod 8), by decide⟩, ⟨(6 : ZMod 8), by decide⟩, ?_⟩
    rw [SimpleGraph.hasPerfectStateTransfer_def]
    exact ⟨_, hasPerfectStateTransferAt_zeroDivisorGraph_eight⟩
  · refine ⟨⟨(3 : ZMod 9), by decide⟩, ⟨(6 : ZMod 9), by decide⟩, ?_⟩
    rw [SimpleGraph.hasPerfectStateTransfer_def]
    exact ⟨_, hasPerfectStateTransferAt_zeroDivisorGraph_nine⟩
  · refine ⟨⟨(p : ZMod (3 * p)), prime_mem_nonZeroZeroDivisors_three_mul hp⟩,
      ⟨((2 * p : ℕ) : ZMod (3 * p)), two_mul_prime_mem_nonZeroZeroDivisors_three_mul hp⟩, ?_⟩
    rw [SimpleGraph.hasPerfectStateTransfer_def]
    exact ⟨_, hasPerfectStateTransferAt_zeroDivisorGraph_three_mul_prime hp hp3⟩

end HasPST

/-! ### 3. Distance Partitions, Cartesian Products, and `P_2 □ K_{1,4}` (`Remark 4.6`) -/

section DistancePartitionAndBoxProd

/-- Local decidability of adjacency on `completeBipartiteGraph V W`. -/
local instance instDecidableRelCompleteBipartiteGraphAdjBox (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj := fun a b ↦
  decidable_of_iff' _ (completeBipartiteGraph_adj V W a b).to_iff

/-- The distance partition `Δ_u` of a simple graph `G` rooted at vertex `u`, mapping each vertex `v`
to the graph distance `G.dist u v`. -/
noncomputable def distancePartition {V : Type*} (G : SimpleGraph V) (u : V) : V → ℕ :=
  fun v ↦ G.dist u v

/-- Definitional unfolding of `distancePartition`. -/
theorem distancePartition_def {V : Type*} (G : SimpleGraph V) (u : V) :
    distancePartition G u = fun v ↦ G.dist u v := rfl

/-- Entrywise evaluation of `distancePartition`. -/
@[simp, grind =]
theorem distancePartition_apply {V : Type*} (G : SimpleGraph V) (u v : V) :
    distancePartition G u v = G.dist u v := rfl

private lemma kronecker_one_pow {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (A : Matrix V₁ V₁ ℂ) (m : ℕ) :
    (A ⊗ₖ (1 : Matrix V₂ V₂ ℂ)) ^ m = (A ^ m) ⊗ₖ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

private lemma one_kronecker_pow {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (B : Matrix V₂ V₂ ℂ) (m : ℕ) :
    ((1 : Matrix V₁ V₁ ℂ) ⊗ₖ B) ^ m = 1 ⊗ₖ (B ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private lemma exp_kronecker_one {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (A : Matrix V₁ V₁ ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix V₂ V₂ ℂ)) = NormedSpace.exp A ⊗ₖ 1 := by
  let f : Matrix V₁ V₁ ℂ →+ Matrix (V₁ × V₂) (V₁ × V₂) ℂ :=
    { toFun := fun X ↦ X ⊗ₖ (1 : Matrix V₂ V₂ ℂ)
      map_zero' := Matrix.zero_kronecker _
      map_add' := fun X Y ↦ Matrix.add_kronecker X Y 1 }
  have hf_cont : Continuous f := by
    refine continuous_pi fun ij ↦ continuous_pi fun kl ↦ ?_
    change Continuous fun X : Matrix V₁ V₁ ℂ ↦ X ij.1 kl.1 * (1 : Matrix V₂ V₂ ℂ) ij.2 kl.2
    have hrow : Continuous fun X : Matrix V₁ V₁ ℂ ↦ X ij.1 := continuous_apply ij.1
    have hentry : Continuous fun X : Matrix V₁ V₁ ℂ ↦ X ij.1 kl.1 :=
      (continuous_apply kl.1).comp hrow
    exact hentry.mul continuous_const
  have hsumA : Summable (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • A ^ m) :=
    open scoped Matrix.Norms.Operator in NormedSpace.expSeries_summable' (𝕂 := ℚ) A
  have hhas : HasSum (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • (A ⊗ₖ (1 : Matrix V₂ V₂ ℂ)) ^ m)
      (NormedSpace.exp A ⊗ₖ 1) := by
    rw [NormedSpace.exp_eq_tsum_rat]
    have hseq :
        (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • (A ⊗ₖ (1 : Matrix V₂ V₂ ℂ)) ^ m) =
          (fun m : ℕ ↦ f ((m.factorial : ℚ)⁻¹ • A ^ m)) := by
      ext m i j
      simp [f, kronecker_one_pow]
    rw [hseq]
    exact hsumA.hasSum.map f hf_cont
  rw [NormedSpace.exp_eq_tsum_rat]
  exact HasSum.tsum_eq hhas

private lemma exp_one_kronecker {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (B : Matrix V₂ V₂ ℂ) :
    NormedSpace.exp ((1 : Matrix V₁ V₁ ℂ) ⊗ₖ B) = 1 ⊗ₖ NormedSpace.exp B := by
  let f : Matrix V₂ V₂ ℂ →+ Matrix (V₁ × V₂) (V₁ × V₂) ℂ :=
    { toFun := fun Y ↦ (1 : Matrix V₁ V₁ ℂ) ⊗ₖ Y
      map_zero' := Matrix.kronecker_zero _
      map_add' := fun X Y ↦ Matrix.kronecker_add 1 X Y }
  have hf_cont : Continuous f := by
    refine continuous_pi fun ij ↦ continuous_pi fun kl ↦ ?_
    change Continuous fun Y : Matrix V₂ V₂ ℂ ↦ (1 : Matrix V₁ V₁ ℂ) ij.1 kl.1 * Y ij.2 kl.2
    have hrow : Continuous fun Y : Matrix V₂ V₂ ℂ ↦ Y ij.2 := continuous_apply ij.2
    have hentry : Continuous fun Y : Matrix V₂ V₂ ℂ ↦ Y ij.2 kl.2 :=
      (continuous_apply kl.2).comp hrow
    exact continuous_const.mul hentry
  have hsumB : Summable (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • B ^ m) :=
    open scoped Matrix.Norms.Operator in NormedSpace.expSeries_summable' (𝕂 := ℚ) B
  have hhas : HasSum (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • ((1 : Matrix V₁ V₁ ℂ) ⊗ₖ B) ^ m)
      (1 ⊗ₖ NormedSpace.exp B) := by
    rw [NormedSpace.exp_eq_tsum_rat]
    have hseq :
        (fun m : ℕ ↦ (m.factorial : ℚ)⁻¹ • ((1 : Matrix V₁ V₁ ℂ) ⊗ₖ B) ^ m) =
          (fun m : ℕ ↦ f ((m.factorial : ℚ)⁻¹ • B ^ m)) := by
      ext m i j
      simp [f, one_kronecker_pow]
    rw [hseq]
    exact hsumB.hasSum.map f hf_cont
  rw [NormedSpace.exp_eq_tsum_rat]
  exact HasSum.tsum_eq hhas

/-- **Cartesian-product quantum walk factorization**: the transition amplitude of `G₁ □ G₂` is the
product of the factor transition amplitudes. -/
theorem quantumWalk_boxProd {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (t : ℝ) (u₁ v₁ : V₁) (u₂ v₂ : V₂) :
    (G₁ □ G₂).quantumWalk t (u₁, u₂) (v₁, v₂) =
      G₁.quantumWalk t u₁ v₁ * G₂.quantumWalk t u₂ v₂ := by
  have hexp :
      NormedSpace.exp ((Complex.I * (t : ℂ)) • (G₁ □ G₂).adjMatrix ℂ) =
        NormedSpace.exp ((Complex.I * (t : ℂ)) • G₁.adjMatrix ℂ) ⊗ₖ
          NormedSpace.exp ((Complex.I * (t : ℂ)) • G₂.adjMatrix ℂ) := by
    rw [SimpleGraph.adjMatrix_boxProd, Matrix.smul_kroneckerSum, Matrix.kroneckerSum_def]
    rw [Matrix.exp_add_of_commute
      (((Complex.I * (t : ℂ)) • G₁.adjMatrix ℂ) ⊗ₖ (1 : Matrix V₂ V₂ ℂ))
      ((1 : Matrix V₁ V₁ ℂ) ⊗ₖ ((Complex.I * (t : ℂ)) • G₂.adjMatrix ℂ))
      (Matrix.commute_kronecker_one_one_kronecker _ _)]
    rw [exp_kronecker_one, exp_one_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]
  rw [SimpleGraph.quantumWalk_def, SimpleGraph.quantumWalk_def, SimpleGraph.quantumWalk_def,
    hexp, Matrix.kronecker_apply]

private def starFourPartition : Fin 1 ⊕ Fin 4 → Fin 2
  | .inl _ => 0
  | .inr _ => 1

private lemma starFourPartition_surjective : Function.Surjective starFourPartition
  | 0 => ⟨.inl 0, rfl⟩
  | 1 => ⟨.inr 0, rfl⟩

private def starFourQuotient : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 1 => 4
    | 1, 0 => 1
    | _, _ => 0

private lemma isEquitablePartition_starFourPartition :
    Matrix.IsEquitablePartition starFourPartition starFourQuotient
      ((completeBipartiteGraph (Fin 1) (Fin 4)).adjMatrix ℝ) := by
  have hcell0 :
      (Finset.univ.filter fun w : Fin 1 ⊕ Fin 4 ↦ starFourPartition w = 0) = {.inl 0} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases w with i | j <;> [fin_cases i; fin_cases j] <;> simp [starFourPartition]
  have hcell1 :
      (Finset.univ.filter fun w : Fin 1 ⊕ Fin 4 ↦ starFourPartition w = 1) =
        Finset.univ.image Sum.inr := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rcases w with i | j <;> [fin_cases i; fin_cases j] <;> simp [starFourPartition]
  intro u b
  rcases u with i | j <;> [fin_cases i; fin_cases j] <;> match b with
    | 0 =>
      rw [hcell0, Finset.sum_singleton]
      simp [starFourPartition, starFourQuotient, SimpleGraph.adjMatrix_apply,
        completeBipartiteGraph_adj]
    | 1 =>
      rw [hcell1, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
      simp [starFourPartition, starFourQuotient, SimpleGraph.adjMatrix_apply,
        completeBipartiteGraph_adj]

private lemma symmetrizedEquitableQuotient_starFour :
    Matrix.symmetrizedEquitableQuotient starFourPartition starFourQuotient =
      (2 : ℝ) • (SimpleGraph.pathGraph 2).adjMatrix ℝ := by
  ext i j
  rw [symmetrizedEquitableQuotient_apply_eq_sqrt_mul starFourPartition_surjective
    isEquitablePartition_starFourPartition]
  fin_cases i <;> fin_cases j <;>
    simp [starFourQuotient, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private lemma quantumWalk_starFour_center_norm :
    ‖(completeBipartiteGraph (Fin 1) (Fin 4)).quantumWalk (Real.pi / 2)
      (.inl 0) (.inl 0)‖ = 1 := by
  let K := completeBipartiteGraph (Fin 1) (Fin 4)
  have hsing : ∀ w : Fin 1 ⊕ Fin 4,
      starFourPartition w = starFourPartition (.inl 0) → w = .inl 0 := by
    intro w hw
    rcases w with i | j
    · fin_cases i; rfl
    · simp [starFourPartition] at hw
  have hrev : K.quantumWalk (-(Real.pi / 2)) (.inl 0) (.inl 0) =
      star (K.quantumWalk (Real.pi / 2) (.inl 0) (.inl 0)) := by
    have hc := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 4) (Fin 1 ⊕ Fin 4) ℂ ↦ M (.inl 0) (.inl 0))
      (K.quantumWalk_conjTranspose (Real.pi / 2))
    simpa [Matrix.conjTranspose_apply] using hc.symm
  have hwalk := quantumWalk_neg_apply_eq_exp_symmetrizedEquitableQuotient
    starFourPartition_surjective isEquitablePartition_starFourPartition hsing hsing (Real.pi / 2)
  rw [symmetrizedEquitableQuotient_starFour] at hwalk
  simp only [starFourPartition] at hwalk
  have hmat :
      (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) •
          (((2 : ℝ) • (SimpleGraph.pathGraph 2).adjMatrix ℝ).map Complex.ofRealHom) =
        (Complex.I * ((-Real.pi : ℝ) : ℂ)) • (SimpleGraph.pathGraph 2).adjMatrix ℂ := by
    have hmap : (((2 : ℝ) • (SimpleGraph.pathGraph 2).adjMatrix ℝ).map Complex.ofRealHom) =
        (2 : ℂ) • (SimpleGraph.pathGraph 2).adjMatrix ℂ := by
      ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
        Complex.ofRealHom_eq_coe, smul_eq_mul]
      split_ifs <;> norm_num
    rw [hmap, smul_smul]
    congr 1
    push_cast
    ring
  change K.quantumWalk (-(Real.pi / 2)) (.inl 0) (.inl 0) = _ at hwalk
  rw [hmat, ← SimpleGraph.quantumWalk_def, SimpleGraph.quantumWalk_pathGraph_two_zero_zero,
    ← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi] at hwalk
  rw [← norm_star, ← hrev, hwalk]
  simp

/-- **Remark 4.6 (PST on `P_2 □ K_{1,4}` at `π / 2`)**: `P_2 □ K_{1,4}` admits perfect state
transfer between `(0, c)` and `(1, c)` at time `τ = π / 2`. -/
theorem hasPerfectStateTransferAt_boxProd_pathGraph_two_star_four :
    (SimpleGraph.pathGraph 2 □ completeBipartiteGraph (Fin 1) (Fin 4)).HasPerfectStateTransferAt
      ((0 : Fin 2), Sum.inl (0 : Fin 1)) ((1 : Fin 2), Sum.inl (0 : Fin 1)) (Real.pi / 2) := by
  rw [SimpleGraph.hasPerfectStateTransferAt_iff_norm_eq_one]
  refine ⟨by decide, by positivity, ?_⟩
  rw [quantumWalk_boxProd, norm_mul]
  have hp2 : ‖(SimpleGraph.pathGraph 2).quantumWalk (Real.pi / 2) 0 1‖ = 1 :=
    ((SimpleGraph.pathGraph 2).hasPerfectStateTransferAt_iff_norm_eq_one 0 1 (Real.pi / 2)).mp
      SimpleGraph.hasPerfectStateTransferAt_pathGraph_two |>.2.2
  rw [hp2, quantumWalk_starFour_center_norm, mul_one]

/-- **Remark 4.6 (PST on `P_2 □ K_{1,4}`)**: `P_2 □ K_{1,4}` admits perfect state transfer between
`(0, c)` and `(1, c)`. -/
theorem hasPerfectStateTransfer_boxProd_pathGraph_two_star_four :
    (SimpleGraph.pathGraph 2 □ completeBipartiteGraph (Fin 1) (Fin 4)).HasPerfectStateTransfer
      ((0 : Fin 2), Sum.inl (0 : Fin 1)) ((1 : Fin 2), Sum.inl (0 : Fin 1)) := by
  rw [SimpleGraph.hasPerfectStateTransfer_def]
  exact ⟨Real.pi / 2, hasPerfectStateTransferAt_boxProd_pathGraph_two_star_four⟩

private lemma boxProd_pathGraph_two_star_four_dist_zero_one :
    (SimpleGraph.pathGraph 2 □ completeBipartiteGraph (Fin 1) (Fin 4)).dist
      ((0 : Fin 2), Sum.inl (0 : Fin 1)) ((1 : Fin 2), Sum.inl (0 : Fin 1)) = 1 := by
  rw [SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
  simp

private lemma boxProd_pathGraph_two_star_four_dist_one_leaf :
    (SimpleGraph.pathGraph 2 □ completeBipartiteGraph (Fin 1) (Fin 4)).dist
      ((1 : Fin 2), Sum.inl (0 : Fin 1)) ((1 : Fin 2), Sum.inr (0 : Fin 4)) = 1 := by
  rw [SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.boxProd_adj, completeBipartiteGraph_adj]
  simp

private lemma boxProd_pathGraph_two_star_four_dist_zero_leaf :
    (SimpleGraph.pathGraph 2 □ completeBipartiteGraph (Fin 1) (Fin 4)).dist
      ((0 : Fin 2), Sum.inl (0 : Fin 1)) ((1 : Fin 2), Sum.inr (0 : Fin 4)) = 2 := by
  let G := SimpleGraph.pathGraph 2 □ completeBipartiteGraph (Fin 1) (Fin 4)
  let u : Fin 2 × (Fin 1 ⊕ Fin 4) := (0, .inl 0)
  let v : Fin 2 × (Fin 1 ⊕ Fin 4) := (1, .inl 0)
  let w : Fin 2 × (Fin 1 ⊕ Fin 4) := (1, .inr 0)
  have huv : G.Adj u v := by
    rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]; simp [u, v]
  have hvw : G.Adj v w := by
    rw [SimpleGraph.boxProd_adj, completeBipartiteGraph_adj]; simp [v, w]
  have hle : G.dist u w ≤ 2 := by
    simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hvw .nil))
  have hreach : G.Reachable u w :=
    (SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hvw .nil)).reachable
  have hne0 : G.dist u w ≠ 0 := fun h0 ↦
    (by decide : u ≠ w) ((hreach.dist_eq_zero_iff).mp h0)
  have hne1 : G.dist u w ≠ 1 := by
    rw [ne_eq, SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.boxProd_adj, completeBipartiteGraph_adj]
    simp [u, w]
  change G.dist u w = 2
  omega

/-- **Remark 4.6 (`Δ_{(0,c)} ≠ Δ_{(1,c)}`)**: on `P_2 □ K_{1,4}`, the distance partitions rooted
at `(0, c)` and `(1, c)` are distinct. -/
theorem distancePartition_ne_boxProd_pathGraph_two_star_four :
    distancePartition
      (SimpleGraph.pathGraph 2 □ completeBipartiteGraph (Fin 1) (Fin 4))
      ((0 : Fin 2), Sum.inl (0 : Fin 1)) ≠
    distancePartition
      (SimpleGraph.pathGraph 2 □ completeBipartiteGraph (Fin 1) (Fin 4))
      ((1 : Fin 2), Sum.inl (0 : Fin 1)) := by
  intro h
  have h0 := congrFun h ((0 : Fin 2), Sum.inl (0 : Fin 1))
  rw [distancePartition_apply, distancePartition_apply, SimpleGraph.dist_self,
    SimpleGraph.dist_comm, boxProd_pathGraph_two_star_four_dist_zero_one] at h0
  omega

/-- **Remark 4.6 (no relabeling between `Δ_{(0,c)}` and `Δ_{(1,c)}`)**: no bijection on `ℕ` maps
the fibers of `distancePartition G (0, c)` to those of `distancePartition G (1, c)`, because
`(0, c)` is a singleton fiber in `Δ_{(0,c)}` while `(0, c)` and `(1, l_1)` share distance `1` from
`(1, c)`. -/
theorem not_exists_equiv_distancePartition_boxProd_pathGraph_two_star_four :
    ¬ ∃ σ : ℕ ≃ ℕ,
      σ ∘ distancePartition
        (SimpleGraph.pathGraph 2 □ completeBipartiteGraph (Fin 1) (Fin 4))
        ((0 : Fin 2), Sum.inl (0 : Fin 1)) =
      distancePartition
        (SimpleGraph.pathGraph 2 □ completeBipartiteGraph (Fin 1) (Fin 4))
        ((1 : Fin 2), Sum.inl (0 : Fin 1)) := by
  rintro ⟨σ, hσ⟩
  have hu := congrFun hσ ((0 : Fin 2), Sum.inl (0 : Fin 1))
  have hw := congrFun hσ ((1 : Fin 2), Sum.inr (0 : Fin 4))
  simp only [Function.comp_apply, distancePartition_apply, SimpleGraph.dist_self,
    boxProd_pathGraph_two_star_four_dist_zero_leaf,
    boxProd_pathGraph_two_star_four_dist_one_leaf] at hu hw
  rw [SimpleGraph.dist_comm, boxProd_pathGraph_two_star_four_dist_zero_one] at hu
  have h02 : (0 : ℕ) = 2 := σ.injective (hu.trans hw.symm)
  omega

/-- **Remark 4.6 (`π_{(0,c)} = π_{(1,c)}`)**: on `P_2 □ K_{1,4}`, the vertex coarsest equitable
partitions rooted at `(0, c)` and `(1, c)` coincide. -/
theorem vertexCep_eq_boxProd_pathGraph_two_star_four :
    vertexCep
      (SimpleGraph.pathGraph 2 □ completeBipartiteGraph (Fin 1) (Fin 4))
      ((0 : Fin 2), Sum.inl (0 : Fin 1)) =
    vertexCep
      (SimpleGraph.pathGraph 2 □ completeBipartiteGraph (Fin 1) (Fin 4))
      ((1 : Fin 2), Sum.inl (0 : Fin 1)) :=
  hasPerfectStateTransferAt_vertexCep_eq hasPerfectStateTransferAt_boxProd_pathGraph_two_star_four

end DistancePartitionAndBoxProd

end Papers.arxiv_2605_00518
