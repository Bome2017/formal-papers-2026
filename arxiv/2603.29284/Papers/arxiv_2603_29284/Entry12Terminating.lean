module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   new identities connecting Ramanujan-Göllnitz-Gordon continued fraction and Ramanujan's
   continued fraction of order four", arXiv:2603.29284, https://arxiv.org/abs/2603.29284.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29284.Entry12

import PaperLib.Analysis.QCalculus.Summation
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Ramanujan's Notebook Entry 12: Terminating Regime, Non-Vacuity Witness, and Errata

Terminating-case evaluations, domain-authentic witness, and source-errata counterexamples for
Entry 12 `\eqref{gcf}` of Ramanujan's Second Notebook (`arXiv:2603.29284v2`, Sec. 1), formalized
under standard Lean axioms on top of `Papers.arxiv_2603_29284.Entry12`.

## Main declarations

* `entry12GCF_nums_terminating`, `entry12GCF_dens_terminating`, `entry12GCF_convs_terminating`,
  `entry12GCF_convs_terminating_symm`: unconditional finite $q$-Pochhammer evaluations at depth
  $m + 1$ when $k = l q^{2m+1}$ or $l = k q^{2m+1}$ ($m \in \mathbb{N}$).
* `entry12GCF_convs_terminating_int`, `tendsto_entry12GCF_terminating_int`: finite-convergent and
  asymptotic evaluations for arbitrary integer terminating exponents $m \in \mathbb{Z}$.
* `tendsto_entry12GCF_witness`: non-vacuity witness at $(k, l, q) = (1/4, 1/2, 1/2)$ converging
  to $8 / 7 \ne 0$.
* `erratum_pow_typo_counterexample`, `erratum_pole_counterexample`: genuine counterexamples to the
  literal printed terminating hypothesis $k = l^{2m+1}$ and to the omitted denominator
  nonvanishing condition $(k^2 q; q^4)_\infty (l^2 q; q^4)_\infty \ne 0$.

## Source correspondence & errata

* `Identities_on_RGGCF_and_RCF_4_ArXiv_2.tex`
  (`arXiv:2603.29284v2`,
  Sec. 1, `\eqref{gcf}`).
1. Section 1 prints "$k = l^{2m+1}$" ($m \in \mathbb{Z}$, omitting the factor $q^{2m+1}$ and
   $|q| < 1$); intended is $k = l q^{2m+1}$ with $|q| < 1$ (`erratum_pow_typo_counterexample`).
2. `\eqref{gcf}` omits $(k^2 q; q^4)_\infty (l^2 q; q^4)_\infty \ne 0$
   (`erratum_pole_counterexample` at $k = 2, l = 0, q = 1/4$); asymptotic convergence in the
   terminating regime (`tendsto_entry12GCF_terminating_int`) also requires $\lVert k l \rVert \ne 1$
   while finite convergent formulas hold unconditionally.
-/

public section

namespace Papers.arxiv_2603_29284

open Filter Metric TauCeti QCalculus GenContFract
open scoped Topology

/-! ### Terminating regime: `k = l * q ^ (2 * m + 1)` and `l = k * q ^ (2 * m + 1)` -/

section TerminatingCase

private noncomputable def e12A' (k l q : ℂ) (i : ℕ) : ℂ :=
  (k - l * q ^ (2 * i + 1)) * (l - k * q ^ (2 * i + 1))
private noncomputable def e12B' (k l q : ℂ) (i : ℕ) : ℂ := (1 - k * l) * (q ^ (2 * i + 2) + 1)

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 :=
  norm_pow q 2 ▸ pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma norm_pow4_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 4‖ < 1 :=
  norm_pow q 4 ▸ pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

private lemma norm_mul_pow_lt_one {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (n : ℕ) :
    ‖a * q ^ n‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha

private lemma one_add_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
  have h := norm_le_norm_sub_add (1 : ℂ) (-z)
  rw [norm_one, norm_neg, sub_neg_eq_add] at h
  exact norm_pos_iff.mp (by linarith)

private lemma qPochhammer_ne_zero_of_norm_lt_one {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (n : ℕ) : qPochhammer a q n ≠ 0 := by
  rw [qPochhammer_ne_zero_iff]; intro j _ hj
  exact lt_irrefl 1 (by simpa [hj] using norm_mul_pow_lt_one hq ha j)

private lemma qPochhammer_neg_sq_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    qPochhammer (-(q ^ 2)) (q ^ 2) m ≠ 0 :=
  qPochhammer_ne_zero_of_norm_lt_one (norm_sq_lt_one hq)
    (by simpa only [norm_neg] using norm_sq_lt_one hq) m

private lemma qPochhammerInf_neg_sq_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-(q ^ 2)) (q ^ 2) ≠ 0 :=
  qPochhammerInf_ne_zero_of_norm_lt_one (norm_sq_lt_one hq)
    (by simpa only [norm_neg] using norm_sq_lt_one hq)

private lemma differentiable_entry12Rec (k l q : ℂ → ℂ) (X : ℕ → ℂ → ℂ)
    (hk : Differentiable ℂ k) (hl : Differentiable ℂ l) (hq : Differentiable ℂ q)
    (h0 : Differentiable ℂ (X 0)) (h1 : Differentiable ℂ (X 1))
    (hrec : ∀ n z, X (n + 2) z = e12B' (k z) (l z) (q z) n * X (n + 1) z +
      e12A' (k z) (l z) (q z) n * X n z) : ∀ n : ℕ, Differentiable ℂ (X n) := fun n ↦ by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih0 ih1 =>
    rw [show X (n + 2) = fun z ↦ e12B' (k z) (l z) (q z) n * X (n + 1) z +
        e12A' (k z) (l z) (q z) n * X n z from funext (hrec n)]
    exact ((by dsimp only [e12B']; fun_prop : Differentiable ℂ _).mul ih1).add
      ((by dsimp only [e12A']; fun_prop : Differentiable ℂ _).mul ih0)

private lemma differentiable_qPochhammer_comp {a p : ℂ → ℂ} (ha : Differentiable ℂ a)
    (hp : Differentiable ℂ p) (m : ℕ) : Differentiable ℂ (fun z ↦ qPochhammer (a z) (p z) m) := by
  induction m with
  | zero => simp [differentiable_const]
  | succ m ih =>
    simp_rw [qPochhammer_succ]
    exact ih.mul ((differentiable_const (1 : ℂ)).sub (ha.mul (hp.pow m)))

private lemma eq_univ_of_ball_eq {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hsmall : ∀ {z : ℂ}, ‖z‖ < 1 / 2 → F z = G z) (z : ℂ) : F z = G z :=
  ((hF.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (hG.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ 0)
    (((eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0 : ℂ)
      (by norm_num : (0 : ℝ) < 1 / 2))).mono fun w hw ↦
        hsmall (by simpa [mem_ball, dist_zero_right] using hw)).frequently)) (Set.mem_univ z)

private lemma e12_terminating_lift (m r : ℕ) (F : ℂ → ℂ → ℂ → ℂ) (a : ℂ → ℂ)
    (ha : Differentiable ℂ a)
    (hFq : ∀ l : ℂ, Differentiable ℂ fun z ↦ F (l * z ^ (2 * m + 1)) l z)
    (hFl : ∀ q' : ℂ, Differentiable ℂ fun w ↦ F (w * q' ^ (2 * m + 1)) w q')
    (hsmall : ∀ {l' q' : ℂ}, ‖l'‖ < 1 / 2 → ‖q'‖ < 1 / 2 →
      F (l' * q' ^ (2 * m + 1)) l' q' =
        qPochhammer (-(q' ^ 2)) (q' ^ 2) m * qPochhammer (l' ^ 2 * a q') (q' ^ 4) r) (l q : ℂ) :
    F (l * q ^ (2 * m + 1)) l q =
      qPochhammer (-(q ^ 2)) (q ^ 2) m * qPochhammer (l ^ 2 * a q) (q ^ 4) r := by
  have hGz : Differentiable ℂ fun z ↦
      qPochhammer (-(z ^ 2)) (z ^ 2) m * qPochhammer (l ^ 2 * a z) (z ^ 4) r :=
    (differentiable_qPochhammer_comp (differentiable_id.pow 2).neg
      (differentiable_id.pow 2) m).mul
      (differentiable_qPochhammer_comp ((differentiable_const (l ^ 2)).mul ha)
        (differentiable_id.pow 4) r)
  refine eq_univ_of_ball_eq (hFq l) hGz (fun {q'} hq' ↦ ?_) q
  have hGw : Differentiable ℂ fun w ↦
      qPochhammer (-(q' ^ 2)) (q' ^ 2) m * qPochhammer (w ^ 2 * a q') (q' ^ 4) r :=
    (differentiable_const _).mul (differentiable_qPochhammer_comp
      ((differentiable_id.pow 2).mul_const (a q')) (differentiable_const (q' ^ 4)) r)
  exact eq_univ_of_ball_eq (hFl q') hGw (fun hw ↦ hsmall hw hq') l

/-- Exact finite $q$-Pochhammer formula for `(entry12GCF (l * q ^ (2 * m + 1)) l q).nums (m + 1)`
valid for all `l, q : ℂ` and `m : ℕ`. -/
theorem entry12GCF_nums_terminating (l q : ℂ) (m : ℕ) :
    (entry12GCF (l * q ^ (2 * m + 1)) l q).nums (m + 1) =
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m *
        TauCeti.qPochhammer (l ^ 2 * q ^ 3) (q ^ 4) m := by
  refine e12_terminating_lift m m (fun k l q ↦ (entry12GCF k l q).nums (m + 1)) (fun z ↦ z ^ 3)
    (differentiable_id.pow 3)
    (fun l ↦ differentiable_entry12Rec (fun z ↦ l * z ^ (2 * m + 1)) (fun _ ↦ l) id
      (fun n z ↦ (entry12GCF (l * z ^ (2 * m + 1)) l z).nums n)
      ((differentiable_const l).mul (differentiable_id.pow _)) (differentiable_const l)
      differentiable_id (by simp [differentiable_const]) (by simp [differentiable_const])
      (fun n z ↦ entry12GCF_nums_recurrence _ l z n) (m + 1))
    (fun q' ↦ differentiable_entry12Rec (fun w ↦ w * q' ^ (2 * m + 1)) id (fun _ ↦ q')
      (fun n w ↦ (entry12GCF (w * q' ^ (2 * m + 1)) w q').nums n)
      (differentiable_id.mul (differentiable_const _)) differentiable_id (differentiable_const q')
      (by simp [differentiable_const]) (by simp [differentiable_const])
      (fun n w ↦ entry12GCF_nums_recurrence _ w q' n) (m + 1))
    (fun hl hq ↦ (entry12GCF_terminating_of_norm_lt_half m hl hq).1) l q

/-- Exact finite $q$-Pochhammer formula for `(entry12GCF (l * q ^ (2 * m + 1)) l q).dens (m + 1)`
valid for all `l, q : ℂ` and `m : ℕ`. -/
theorem entry12GCF_dens_terminating (l q : ℂ) (m : ℕ) :
    (entry12GCF (l * q ^ (2 * m + 1)) l q).dens (m + 1) =
      TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m *
        TauCeti.qPochhammer (l ^ 2 * q) (q ^ 4) (m + 1) := by
  refine e12_terminating_lift m (m + 1) (fun k l q ↦ (entry12GCF k l q).dens (m + 1)) id
    differentiable_id
    (fun l ↦ differentiable_entry12Rec (fun z ↦ l * z ^ (2 * m + 1)) (fun _ ↦ l) id
      (fun n z ↦ (entry12GCF (l * z ^ (2 * m + 1)) l z).dens n)
      ((differentiable_const l).mul (differentiable_id.pow _)) (differentiable_const l)
      differentiable_id (by simp [differentiable_const])
      (by simp only [entry12GCF_dens_one]; fun_prop)
      (fun n z ↦ entry12GCF_dens_recurrence _ l z n) (m + 1))
    (fun q' ↦ differentiable_entry12Rec (fun w ↦ w * q' ^ (2 * m + 1)) id (fun _ ↦ q')
      (fun n w ↦ (entry12GCF (w * q' ^ (2 * m + 1)) w q').dens n)
      (differentiable_id.mul (differentiable_const _)) differentiable_id (differentiable_const q')
      (by simp [differentiable_const]) (by simp only [entry12GCF_dens_one]; fun_prop)
      (fun n w ↦ entry12GCF_dens_recurrence _ w q' n) (m + 1))
    (fun hl hq ↦ (entry12GCF_terminating_of_norm_lt_half m hl hq).2) l q

/-- Exact finite-convergent evaluation of `entry12GCF (l * q ^ (2 * m + 1)) l q` at depth `m + 1`,
for all `l, q : ℂ` and `m : ℕ` with `TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m ≠ 0`. -/
theorem entry12GCF_convs_terminating (l q : ℂ) (m : ℕ)
    (hqm : TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m ≠ 0) :
    (entry12GCF (l * q ^ (2 * m + 1)) l q).convs (m + 1) =
      TauCeti.qPochhammer (l ^ 2 * q ^ 3) (q ^ 4) m /
        TauCeti.qPochhammer (l ^ 2 * q) (q ^ 4) (m + 1) := by
  rw [conv_eq_num_div_den, entry12GCF_nums_terminating, entry12GCF_dens_terminating]
  exact mul_div_mul_left _ _ hqm

/-- Symmetric finite-convergent evaluation of `entry12GCF k (k * q ^ (2 * m + 1)) q` at depth
`m + 1`, for all `k, q : ℂ` and `m : ℕ` with `TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m ≠ 0`. -/
theorem entry12GCF_convs_terminating_symm (k q : ℂ) (m : ℕ)
    (hqm : TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) m ≠ 0) :
    (entry12GCF k (k * q ^ (2 * m + 1)) q).convs (m + 1) =
      TauCeti.qPochhammer (k ^ 2 * q ^ 3) (q ^ 4) m /
        TauCeti.qPochhammer (k ^ 2 * q) (q ^ 4) (m + 1) := by
  rw [entry12GCF_symm]; exact entry12GCF_convs_terminating k q m hqm

private lemma terminating_rhs_eq_finite {l q : ℂ} (hq : ‖q‖ < 1) (m : ℕ)
    (hk : qPochhammerInf ((l * q ^ (2 * m + 1)) ^ 2 * q) (q ^ 4) ≠ 0)
    (hl : qPochhammerInf (l ^ 2 * q) (q ^ 4) ≠ 0) :
    (qPochhammerInf ((l * q ^ (2 * m + 1)) ^ 2 * q ^ 3) (q ^ 4) *
        qPochhammerInf (l ^ 2 * q ^ 3) (q ^ 4)) /
      (qPochhammerInf ((l * q ^ (2 * m + 1)) ^ 2 * q) (q ^ 4) *
        qPochhammerInf (l ^ 2 * q) (q ^ 4)) =
      qPochhammer (l ^ 2 * q ^ 3) (q ^ 4) m / qPochhammer (l ^ 2 * q) (q ^ 4) (m + 1) := by
  have hq4 := norm_pow4_lt_one hq
  have hk_eq : (l * q ^ (2 * m + 1)) ^ 2 * q = l ^ 2 * q ^ (4 * m + 3) := by ring
  have hsplit_num := qPochhammerInf_eq_qPochhammer_mul hq4 (l ^ 2 * q ^ 3) m
  rw [show l ^ 2 * q ^ 3 * (q ^ 4) ^ m = l ^ 2 * q ^ (4 * m + 3) by rw [← pow_mul]; ring_nf]
    at hsplit_num
  have hsplit_den := qPochhammerInf_eq_qPochhammer_mul hq4 (l ^ 2 * q) (m + 1)
  rw [show l ^ 2 * q * (q ^ 4) ^ (m + 1) = l ^ 2 * q ^ (4 * m + 5) by rw [← pow_mul]; ring_nf]
    at hsplit_den
  rw [hk_eq, show (l * q ^ (2 * m + 1)) ^ 2 * q ^ 3 = l ^ 2 * q ^ (4 * m + 5) by ring,
    hsplit_num, hsplit_den]
  field_simp [show qPochhammerInf (l ^ 2 * q ^ (4 * m + 3)) (q ^ 4) ≠ 0 from hk_eq ▸ hk,
    right_ne_zero_of_mul (hsplit_den ▸ hl), left_ne_zero_of_mul (hsplit_den ▸ hl)]

/-- Exact finite-convergent evaluation for any integer terminating exponent `m : ℤ` with
`k = l * q ^ (2 * m + 1)`, matching the infinite $q$-Pochhammer quotient at the terminating index
`if 0 ≤ m then m.toNat + 1 else (-m).toNat`. -/
theorem entry12GCF_convs_terminating_int {k l q : ℂ} {m : ℤ} (hq : ‖q‖ < 1)
    (hmq : 0 ≤ m ∨ q ≠ 0) (hkl : k = l * q ^ (2 * m + 1))
    (hk : TauCeti.qPochhammerInf (k ^ 2 * q) (q ^ 4) ≠ 0)
    (hl : TauCeti.qPochhammerInf (l ^ 2 * q) (q ^ 4) ≠ 0) :
    (entry12GCF k l q).convs (if 0 ≤ m then m.toNat + 1 else (-m).toNat) =
      (TauCeti.qPochhammerInf (k ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (l ^ 2 * q ^ 3) (q ^ 4)) /
        (TauCeti.qPochhammerInf (k ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (l ^ 2 * q) (q ^ 4)) := by
  by_cases hm : 0 ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    have hkl_nat : k = l * q ^ (2 * m.toNat + 1) := by
      rwa [show (2 * m + 1 : ℤ) = ((2 * m.toNat + 1 : ℕ) : ℤ) by omega, zpow_natCast] at hkl
    subst hkl_nat
    rw [entry12GCF_convs_terminating l q m.toNat (qPochhammer_neg_sq_ne_zero hq m.toNat),
      terminating_rhs_eq_finite hq m.toNat hk hl]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have hq0 : q ≠ 0 := hmq.resolve_left hm; let n : ℕ := (-m - 1).toNat
    have hkl_symm : l = k * q ^ (2 * n + 1) := by
      calc l = l * (q ^ (2 * m + 1) * q ^ ((2 * n + 1 : ℕ) : ℤ)) := by
            rw [← zpow_add₀ hq0, add_comm, show ((2 * n + 1 : ℕ) : ℤ) + (2 * m + 1) = 0 by
              dsimp only [n]; omega, zpow_zero, mul_one]
        _ = k * q ^ (2 * n + 1) := by rw [← mul_assoc, ← hkl, zpow_natCast]
    rw [show (-m).toNat = n + 1 by dsimp only [n]; omega, hkl_symm,
      entry12GCF_convs_terminating_symm k q n (qPochhammer_neg_sq_ne_zero hq n),
      mul_comm (qPochhammerInf (k ^ 2 * q ^ 3) _), mul_comm (qPochhammerInf (k ^ 2 * q) _)]
    exact (terminating_rhs_eq_finite hq n (by rwa [← hkl_symm]) hk).symm

private noncomputable def e12TailDen (k l q : ℂ) (m : ℕ) : ℕ → ℂ
  | 0 => 1 | 1 => e12B' k l q m
  | r + 2 => e12B' k l q (m + r + 1) * e12TailDen k l q m (r + 1) +
      e12A' k l q (m + r + 1) * e12TailDen k l q m r

private lemma e12_tail_prop {k l q : ℂ} {m : ℕ} (ham : e12A' k l q m = 0)
    {X : ℕ → ℂ} (hrec : ∀ n, X (n + 2) = e12B' k l q n * X (n + 1) + e12A' k l q n * X n) :
    ∀ r : ℕ, X (m + 1 + r) = e12TailDen k l q m r * X (m + 1) := fun r ↦ by
  induction r using Nat.twoStepInduction with
  | zero => simp [e12TailDen]
  | one => rw [show m + 1 + 1 = m + 2 by omega, hrec m, ham, zero_mul, add_zero]; rfl
  | more r ih0 ih1 =>
    rw [show m + 1 + (r + 2) = (m + r + 1) + 2 by omega, hrec (m + r + 1),
      show m + r + 1 + 1 = m + 1 + (r + 1) by omega, ih1,
      show m + r + 1 = m + 1 + r by omega, ih0, show e12TailDen k l q m (r + 2) =
      e12B' k l q (m + r + 1) * e12TailDen k l q m (r + 1) +
        e12A' k l q (m + r + 1) * e12TailDen k l q m r from rfl,
      show m + 1 + r = m + r + 1 by omega]; simp only [add_mul, mul_assoc]

private lemma e12TailDen_dual {k l q : ℂ} (hk0 : k ≠ 0) (hl0 : l ≠ 0) (m r : ℕ) :
    e12TailDen k l q m r / (-k * l) ^ r = e12TailDen l⁻¹ k⁻¹ q m r := by
  induction r using Nat.twoStepInduction with
  | zero => simp [e12TailDen]
  | one => simp only [pow_one, e12TailDen, e12B']; field_simp [hk0, hl0]; ring
  | more r ih0 ih1 =>
    set u : ℂ := -k * l
    have hkl : u ≠ 0 := by dsimp only [u]; rw [neg_mul]; exact neg_ne_zero.mpr (mul_ne_zero hk0 hl0)
    rw [e12TailDen, e12TailDen, ← ih1, ← ih0,
      show e12B' l⁻¹ k⁻¹ q (m + r + 1) = e12B' k l q (m + r + 1) / u by
        dsimp only [u, e12B']; field_simp [hk0, hl0]; ring,
      show e12A' l⁻¹ k⁻¹ q (m + r + 1) = e12A' k l q (m + r + 1) / u ^ 2 by
        dsimp only [u, e12A']; field_simp [hk0, hl0]]
    field_simp [hkl]; simp only [pow_add, pow_one]; ring

private lemma sq_eq_pow_of_inv_sq_mul {u q : ℂ} (hu : u ≠ 0) {j : ℕ}
    (hj : u⁻¹ ^ 2 * q * (q ^ 4) ^ j = 1) : u ^ 2 = q ^ (4 * j + 1) := by
  calc u ^ 2 = u ^ 2 * (u⁻¹ ^ 2 * q * (q ^ 4) ^ j) := by rw [hj, mul_one]
    _ = q ^ (4 * j + 1) := by field_simp [hu]; rw [pow_add, pow_one, mul_comm q, ← pow_mul]

private lemma tendsto_entry12GCF_terminating_nat {l q : ℂ} (hq : ‖q‖ < 1) (m : ℕ)
    (hkl : ‖l * q ^ (2 * m + 1) * l‖ ≠ 1)
    (hk : qPochhammerInf ((l * q ^ (2 * m + 1)) ^ 2 * q) (q ^ 4) ≠ 0)
    (hl : qPochhammerInf (l ^ 2 * q) (q ^ 4) ≠ 0) :
    Tendsto (entry12GCF (l * q ^ (2 * m + 1)) l q).convs atTop
      (nhds ((qPochhammerInf ((l * q ^ (2 * m + 1)) ^ 2 * q ^ 3) (q ^ 4) *
          qPochhammerInf (l ^ 2 * q ^ 3) (q ^ 4)) /
        (qPochhammerInf ((l * q ^ (2 * m + 1)) ^ 2 * q) (q ^ 4) *
          qPochhammerInf (l ^ 2 * q) (q ^ 4)))) := by
  let k := l * q ^ (2 * m + 1); rcases hkl.lt_or_gt with hlt | hgt
  · exact tendsto_entry12GCF hlt hq hk hl
  · have hqm0 : q ^ (2 * m + 1) ≠ 0 :=
      fun h ↦ by simp only [h, mul_zero, zero_mul, norm_zero] at hgt; linarith
    have hq0 : q ≠ 0 := fun h ↦ hqm0 (by simp [h])
    have hk0 : k ≠ 0 := fun h ↦ by change 1 < ‖k * l‖ at hgt; simp [h] at hgt; linarith
    have hl0 : l ≠ 0 := fun h ↦ by simp only [h, mul_zero, norm_zero] at hgt; linarith
    have hk'l' : ‖l⁻¹ * k⁻¹‖ < 1 := by
      rw [← mul_inv, norm_inv, mul_comm l k]; exact inv_lt_one_of_one_lt₀ hgt
    have hq4 := norm_pow4_lt_one hq
    have hk'_inf : qPochhammerInf (l⁻¹ ^ 2 * q) (q ^ 4) ≠ 0 := qPochhammerInf_ne_zero hq4 fun j hj ↦
      absurd (show ‖k * l‖ ≤ 1 by
        rw [show k * l = l ^ 2 * q ^ (2 * m + 1) by dsimp only [k]; ring,
          sq_eq_pow_of_inv_sq_mul hl0 hj, ← pow_add, norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le) hgt.not_ge
    have hl'_inf : qPochhammerInf (k⁻¹ ^ 2 * q) (q ^ 4) ≠ 0 :=
      qPochhammerInf_ne_zero hq4 fun j hj ↦ by
        have hkl_eq : l ^ 2 * q ^ (4 * m + 2) = q ^ (4 * j + 1) := by
          rw [← sq_eq_pow_of_inv_sq_mul hk0 hj]; dsimp only [k]; ring
        by_cases hj_le : j ≤ m
        · have hbad : l ^ 2 * q * (q ^ 4) ^ (m - j) = 1 :=
            mul_right_cancel₀ (pow_ne_zero (4 * j + 1) hq0) <| by
              rw [one_mul, ← pow_mul, mul_assoc (l ^ 2) q, ← pow_succ', mul_assoc (l ^ 2),
                ← pow_add, show (4 * (m - j) + 1) + (4 * j + 1) = 4 * m + 2 by omega]
              exact hkl_eq
          rw [qPochhammerInf_eq_qPochhammer_mul hq4 (l ^ 2 * q) (m - j), hbad,
            qPochhammerInf_eq_mul_shift hq4 1, sub_self, zero_mul, mul_zero] at hl; exact hl rfl
        · exact absurd (show ‖k * l‖ ≤ 1 by
            rw [show k * l = l ^ 2 * q ^ (2 * m + 1) by dsimp only [k]; ring,
              show l ^ 2 = q ^ (4 * (j - m) - 1) from mul_right_cancel₀ (pow_ne_zero _ hq0) <| by
                rw [hkl_eq, ← pow_add]; congr 1; omega, ← pow_add, norm_pow]
            exact pow_le_one₀ (norm_nonneg q) hq.le) hgt.not_ge
    have hlim'_ne : qPochhammerInf (-(q ^ 2)) (q ^ 2) * qPochhammerInf (l⁻¹ ^ 2 * q) (q ^ 4) *
        qPochhammerInf (k⁻¹ ^ 2 * q) (q ^ 4) /
        ((1 + l⁻¹ * k⁻¹) * qPochhammerInf (-l⁻¹ * k⁻¹ * q ^ 2) (q ^ 2)) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (qPochhammerInf_neg_sq_ne_zero hq) hk'_inf) hl'_inf)
        (mul_ne_zero (one_add_ne_zero_of_norm_lt_one hk'l')
          (qPochhammerInf_ne_zero_of_norm_lt_one (a := -l⁻¹ * k⁻¹ * q ^ 2) (norm_sq_lt_one hq)
            (by rw [show -l⁻¹ * k⁻¹ * q ^ 2 = (-(l⁻¹ * k⁻¹)) * q ^ 2 by ring]
                exact norm_mul_pow_lt_one hq (by simpa only [norm_neg] using hk'l') 2)))
    have ham : e12A' k l q m = 0 := by dsimp only [e12A', k]; ring
    have ham' : e12A' l⁻¹ k⁻¹ q m = 0 := by
      dsimp only [e12A']; rw [show l⁻¹ - k⁻¹ * q ^ (2 * m + 1) = 0 by
        dsimp only [k]; field_simp [hl0, hqm0]; ring, zero_mul]
    have hev_tail : ∀ᶠ r : ℕ in atTop, e12TailDen k l q m r ≠ 0 :=
      (((tendsto_entry12GCF_dens hk'l' hq).comp (tendsto_add_atTop_nat (m + 1))).eventually_ne
        hlim'_ne).mono fun r hr ↦ by
        change (entry12GCF l⁻¹ k⁻¹ q).dens (r + (m + 1)) ≠ 0 at hr
        rw [add_comm, e12_tail_prop ham' (fun n ↦ entry12GCF_dens_recurrence l⁻¹ k⁻¹ q n) r] at hr
        exact left_ne_zero_of_mul (e12TailDen_dual hk0 hl0 m r ▸ left_ne_zero_of_mul hr)
    change Tendsto (fun n : ℕ ↦ (entry12GCF k l q).convs n) atTop _
    rw [← tendsto_add_atTop_iff_nat (m + 1)]
    exact tendsto_const_nhds.congr' (hev_tail.mono fun r hr ↦ by
      change _ = (entry12GCF k l q).convs (r + (m + 1))
      rw [add_comm r (m + 1), conv_eq_num_div_den,
        e12_tail_prop ham (fun n ↦ entry12GCF_nums_recurrence k l q n) r,
        e12_tail_prop ham (fun n ↦ entry12GCF_dens_recurrence k l q n) r,
        mul_div_mul_left _ _ hr, ← conv_eq_num_div_den,
        entry12GCF_convs_terminating l q m (qPochhammer_neg_sq_ne_zero hq m),
        terminating_rhs_eq_finite hq m hk hl])

/-- Asymptotic convergence of Ramanujan's Entry 12 continued fraction `entry12GCF k l q` in the
integer terminating regime `k = l * q ^ (2 * m + 1)` (`m : ℤ`), for `‖q‖ < 1`, `q ≠ 0` when
`m < 0`, `‖k * l‖ ≠ 1`, and nonvanishing infinite denominator products. -/
theorem tendsto_entry12GCF_terminating_int {k l q : ℂ} {m : ℤ} (hq : ‖q‖ < 1)
    (hmq : 0 ≤ m ∨ q ≠ 0) (hkl_eq : k = l * q ^ (2 * m + 1)) (hkl_norm : ‖k * l‖ ≠ 1)
    (hk : TauCeti.qPochhammerInf (k ^ 2 * q) (q ^ 4) ≠ 0)
    (hl : TauCeti.qPochhammerInf (l ^ 2 * q) (q ^ 4) ≠ 0) :
    Tendsto (entry12GCF k l q).convs atTop
      (nhds ((TauCeti.qPochhammerInf (k ^ 2 * q ^ 3) (q ^ 4) *
          TauCeti.qPochhammerInf (l ^ 2 * q ^ 3) (q ^ 4)) /
        (TauCeti.qPochhammerInf (k ^ 2 * q) (q ^ 4) *
          TauCeti.qPochhammerInf (l ^ 2 * q) (q ^ 4)))) := by
  by_cases hm : 0 ≤ m
  · rw [show k = l * q ^ (2 * m.toNat + 1) by
      rwa [show (2 * m + 1 : ℤ) = ((2 * m.toNat + 1 : ℕ) : ℤ) by omega, zpow_natCast] at hkl_eq]
      at hk hkl_norm ⊢
    exact tendsto_entry12GCF_terminating_nat hq m.toNat hkl_norm hk hl
  · have hq0 : q ≠ 0 := hmq.resolve_left hm; let n : ℕ := (-m - 1).toNat
    have hkl_symm : l = k * q ^ (2 * n + 1) := by
      calc l = l * (q ^ (2 * m + 1) * q ^ ((2 * n + 1 : ℕ) : ℤ)) := by
            rw [← zpow_add₀ hq0, add_comm, show ((2 * n + 1 : ℕ) : ℤ) + (2 * m + 1) = 0 by
              dsimp only [n]; omega, zpow_zero, mul_one]
        _ = k * q ^ (2 * n + 1) := by rw [← mul_assoc, ← hkl_eq, zpow_natCast]
    have hres := tendsto_entry12GCF_terminating_nat hq n
      (by rwa [← hkl_symm, mul_comm l k]) (by rwa [← hkl_symm]) hk
    rw [← hkl_symm, ← entry12GCF_symm k l q] at hres
    simpa only [mul_comm (qPochhammerInf (l ^ 2 * q ^ 3) _),
      mul_comm (qPochhammerInf (l ^ 2 * q) _)] using hres

end TerminatingCase

/-! ### Domain-authentic witness and source discrepancy counterexamples -/

section Witnesses

/-- Domain-authentic non-vacuity witness for Entry 12 at $k = 1/4, l = 1/2, q = 1/2$
(simultaneously in the analytic domain $\lVert k l \rVert < 1, \lVert q \rVert < 1$ and the
terminating case $k = l q$ with $m = 0$), evaluating to $8 / 7 \ne 0$. -/
theorem tendsto_entry12GCF_witness :
    Tendsto (entry12GCF (1 / 4) (1 / 2) (1 / 2)).convs atTop (nhds (8 / 7)) := by
  have hq4 : ‖(1 / 2 : ℂ) ^ 4‖ < 1 := by norm_num
  have h := tendsto_entry12GCF (by norm_num : ‖(1 / 4 : ℂ) * (1 / 2)‖ < 1)
    (by norm_num : ‖(1 / 2 : ℂ)‖ < 1) (qPochhammerInf_ne_zero_of_norm_lt_one hq4 (by norm_num))
    (qPochhammerInf_ne_zero_of_norm_lt_one hq4 (by norm_num))
  have hs' : qPochhammerInf (1 / 8 : ℂ) (1 / 16) =
      (7 / 8 : ℂ) * qPochhammerInf (1 / 128) (1 / 16) := by
    convert qPochhammerInf_eq_mul_shift (by norm_num : ‖(1 / 16 : ℂ)‖ < 1) (1 / 8 : ℂ) using 2 <;>
      norm_num
  have hp1 : qPochhammerInf (1 / 128 : ℂ) (1 / 16) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)
  have hp2 : qPochhammerInf (1 / 32 : ℂ) (1 / 16) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num)
  rwa [show (qPochhammerInf ((1 / 4 : ℂ) ^ 2 * (1 / 2) ^ 3) ((1 / 2) ^ 4) *
      qPochhammerInf ((1 / 2 : ℂ) ^ 2 * (1 / 2) ^ 3) ((1 / 2) ^ 4)) /
      (qPochhammerInf ((1 / 4 : ℂ) ^ 2 * (1 / 2)) ((1 / 2) ^ 4) *
      qPochhammerInf ((1 / 2 : ℂ) ^ 2 * (1 / 2)) ((1 / 2) ^ 4)) = 8 / 7 by
    norm_num; rw [hs']; field_simp [hp1, hp2]] at h

/-- Source erratum witness 1: under the literal printed condition $k = l^{2m+1}$ at
$k = 2, l = 2, q = 0, m = 0$ (where $\lVert q \rVert < 1$ and the infinite products equal $1$),
`entry12GCF 2 2 0` converges to $-1 / 4$ rather than the product ratio $1$. -/
theorem erratum_pow_typo_counterexample :
    (2 : ℂ) = (2 : ℂ) ^ (2 * (0 : ℤ) + 1) ∧ ‖(0 : ℂ)‖ < 1 ∧
      Tendsto (entry12GCF 2 2 0).convs atTop (nhds (-1 / 4)) ∧
      (TauCeti.qPochhammerInf ((2 : ℂ) ^ 2 * 0 ^ 3) (0 ^ 4) *
          TauCeti.qPochhammerInf ((2 : ℂ) ^ 2 * 0 ^ 3) (0 ^ 4)) /
        (TauCeti.qPochhammerInf ((2 : ℂ) ^ 2 * 0) (0 ^ 4) *
          TauCeti.qPochhammerInf ((2 : ℂ) ^ 2 * 0) (0 ^ 4)) = 1 := by
  have hnums : ∀ n : ℕ, 5 * (entry12GCF 2 2 0).nums n = 1 - (-4 : ℂ) ^ n := fun n ↦ by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp; ring
    | more n ih0 ih1 =>
      rw [show 5 * (entry12GCF 2 2 0).nums (n + 2) = -3 * (5 * (entry12GCF 2 2 0).nums (n + 1)) +
          4 * (5 * (entry12GCF 2 2 0).nums n) by rw [entry12GCF_nums_recurrence]; norm_num; ring,
        ih1, ih0, pow_add, pow_add]; ring
  have hdens : ∀ n : ℕ, (entry12GCF 2 2 0).dens n = (entry12GCF 2 2 0).nums (n + 1) := fun n ↦ by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => rw [entry12GCF_nums_recurrence]; simp
    | more n ih0 ih1 =>
      rw [entry12GCF_dens_recurrence, entry12GCF_nums_recurrence (n := n + 1), ih1, ih0]; norm_num
  have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num : ‖(-1 / 4 : ℂ)‖ < 1)
  have hlim : Tendsto (fun n : ℕ ↦
      ((-1 / 4 : ℂ) ^ n - 1) / ((-1 / 4 : ℂ) ^ (n + 1) * (-4) - (-4 : ℂ))) atTop (nhds (-1 / 4)) :=
    (((hp.sub_const 1).div (((hp.comp (tendsto_add_atTop_nat 1)).mul_const (-4 : ℂ)).sub_const
      (-4 : ℂ)) (by norm_num)).congr fun _ ↦ rfl).trans_eq (by norm_num)
  refine ⟨by norm_num, by norm_num, hlim.congr fun n ↦ ?_, by simp⟩
  rw [conv_eq_num_div_den, hdens n, show (entry12GCF 2 2 0).nums n /
      (entry12GCF 2 2 0).nums (n + 1) = (1 - (-4 : ℂ) ^ n) / (1 - (-4 : ℂ) ^ (n + 1)) by
    rw [← hnums n, ← hnums (n + 1)]; field_simp,
    show (-1 / 4 : ℂ) ^ n = ((-4 : ℂ) ^ n)⁻¹ by rw [← inv_pow]; norm_num,
    show (-1 / 4 : ℂ) ^ (n + 1) = ((-4 : ℂ) ^ (n + 1))⁻¹ by rw [← inv_pow]; norm_num,
    pow_succ (-4 : ℂ) n]; field_simp [pow_ne_zero n (by norm_num : (-4 : ℂ) ≠ 0)]

/-- Source erratum witness 2: at $k = 2, l = 0, q = 1/4$ we have $\lVert k l \rVert < 1$ and
$\lVert q \rVert < 1$, yet $(k^2 q; q^4)_\infty = (1; 1/256)_\infty = 0$ and
`(entry12GCF 2 0 (1/4)).convs` diverges because the denominator continuants tend to `0` while the
numerator continuants tend to a nonzero limit. -/
theorem erratum_pole_counterexample :
    ‖(2 : ℂ) * 0‖ < 1 ∧ ‖(1 / 4 : ℂ)‖ < 1 ∧
      TauCeti.qPochhammerInf ((2 : ℂ) ^ 2 * (1 / 4)) ((1 / 4) ^ 4) = 0 ∧
      ¬ ∃ z : ℂ, Tendsto (entry12GCF 2 0 (1 / 4)).convs atTop (nhds z) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun ⟨z, hz⟩ ↦ ?_⟩
  have hdens := tendsto_entry12GCF_dens (by norm_num : ‖(2 : ℂ) * 0‖ < 1)
    (by norm_num : ‖(1 / 4 : ℂ)‖ < 1)
  rw [show qPochhammerInf ((2 : ℂ) ^ 2 * (1 / 4)) ((1 / 4) ^ 4) = 0 by norm_num, mul_zero,
    zero_mul, zero_div] at hdens
  have hdens_norm : Tendsto (fun n ↦ ‖(entry12GCF 2 0 (1 / 4)).dens n‖) atTop (nhds 0) := by
    simpa using hdens.norm
  have hnums := tendsto_entry12GCF_nums (by norm_num : ‖(2 : ℂ) * 0‖ < 1)
    (by norm_num : ‖(1 / 4 : ℂ)‖ < 1)
  set L : ℂ := qPochhammerInf (-((1 / 4 : ℂ) ^ 2)) ((1 / 4) ^ 2) *
    qPochhammerInf ((2 : ℂ) ^ 2 * (1 / 4) ^ 3) ((1 / 4) ^ 4) *
      qPochhammerInf ((0 : ℂ) ^ 2 * (1 / 4) ^ 3) ((1 / 4) ^ 4) /
    ((1 + (2 : ℂ) * 0) * qPochhammerInf (-(2 : ℂ) * 0 * (1 / 4) ^ 2) ((1 / 4) ^ 2))
  have hL_pos : 0 < ‖L‖ / 2 := half_pos (norm_pos_iff.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero
    (qPochhammerInf_ne_zero_of_norm_lt_one (a := -((1 / 4 : ℂ) ^ 2)) (by norm_num) (by norm_num))
    (qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num))) (by simp)) (by simp)))
  have hdens_ne_pair : ∀ n : ℕ,
      (entry12GCF 2 0 (1 / 4)).dens n ≠ 0 ∨ (entry12GCF 2 0 (1 / 4)).dens (n + 1) ≠ 0 := fun n ↦ by
    induction n with
    | zero => left; simp
    | succ n ih =>
      rcases ih with h | h
      · by_cases h1 : (entry12GCF 2 0 (1 / 4)).dens (n + 1) = 0
        · right; rw [entry12GCF_dens_recurrence, h1, mul_zero, zero_add]
          exact mul_ne_zero (mul_ne_zero (by norm_num) (by simp)) h
        · left; exact h1
      · left; exact h
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hnums.norm.eventually
    (le_mem_nhds (by linarith : ‖L‖ / 2 < ‖L‖)))
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp ((hdens_norm.eventually (gt_mem_nhds
    (by positivity : (0 : ℝ) < (‖L‖ / 2) / (‖z‖ + 2)))).mono fun _ h ↦ h.le)
  obtain ⟨N3, hN3⟩ := eventually_atTop.mp
    (hz.norm.eventually (gt_mem_nhds (by linarith : ‖z‖ < ‖z‖ + 2)))
  have hstep : ∀ k : ℕ, max N1 (max N2 N3) ≤ k → (entry12GCF 2 0 (1 / 4)).dens k ≠ 0 → False :=
    fun k hk hdn ↦ by
      have hconv_ge : ‖z‖ + 2 ≤ ‖(entry12GCF 2 0 (1 / 4)).convs k‖ := by
        rw [conv_eq_num_div_den, norm_div, le_div_iff₀ (norm_pos_iff.mpr hdn)]
        calc (‖z‖ + 2) * ‖(entry12GCF 2 0 (1 / 4)).dens k‖
            ≤ (‖z‖ + 2) * ((‖L‖ / 2) / (‖z‖ + 2)) := mul_le_mul_of_nonneg_left
              (hN2 k ((le_max_left _ _ |>.trans (le_max_right _ _)).trans hk)) (by positivity)
          _ = ‖L‖ / 2 := by field_simp [show ‖z‖ + 2 ≠ 0 by positivity]
          _ ≤ ‖(entry12GCF 2 0 (1 / 4)).nums k‖ := hN1 k ((le_max_left _ _).trans hk)
      linarith [hN3 k ((le_max_right _ _ |>.trans (le_max_right _ _)).trans hk)]
  rcases hdens_ne_pair (max N1 (max N2 N3)) with hdn | hdn <;> exact hstep _ (by omega) hdn

end Witnesses

end Papers.arxiv_2603_29284
