module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37375.Basic
public import Papers.arxiv_2609_37375.Ultrametric

/-!
# Windowed Completeness for Bounded-Window Record Families

This module formalizes Proposition 5.4 of Andrew Lesniewski,
*"Consistent histories and the ultrametric on infinite tensor products of Hilbert spaces"*
(`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `BoundedWindowRecordFamily`, `BoundedWindowHistoryQuotient`,
  `boundedWindow_boundary_summable`, `BoundedWindowRecordFamily.exists_limit_of_fast_cauchy`,
  `BoundedWindowHistoryQuotient.instCompleteSpace`, `boundedWindowHistoryQuotient_complete`:
  pseudo-ultrametric structure and quotient completeness for general bounded-window record
  families of window radius `W` via geometric block pasting $N_l \ge 2^l$.
* `WindowedRecordFamily`, `WindowedHistoryQuotient`,
  `WindowedRecordFamily.exists_limit_of_fast_cauchy`,
  `WindowedHistoryQuotient.instCompleteSpace`, `windowedHistoryQuotient_complete`:
  two-step windowed record families ($r_0(\Omega_0)$ at $m = 0$ and
  $r(\Omega_{m - 1}, \Omega_m)$ at $m \ge 1$) and completeness of their quotient space.

## Source correspondence

* Section 5 and Proposition 5.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter Set
open scoped Real NNReal ComplexInnerProductSpace BigOperators Topology

private lemma cast_succ_pos' (m : ℕ) : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
  exact_mod_cast Nat.succ_pos m

private lemma rpow_neg_le_of_base_le {x y p : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hp : 0 ≤ p) :
    y ^ (-p) ≤ x ^ (-p) := by
  rw [Real.rpow_neg (le_of_lt (lt_of_lt_of_le hx hxy)), Real.rpow_neg (le_of_lt hx)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx p) (Real.rpow_le_rpow (le_of_lt hx) hxy hp)

/-!
## 1. Bounded-Window and Two-Step Windowed Completeness (Proposition 5.4)
-/

/-- Auxiliary tautological record family on unit vectors `{v : H // ‖v‖ = 1}`, used to transport
single-site block-chaining estimates to general bounded-window record maps. -/
private def unitSphereRecordFamily (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    RecordFamily {v : H // ‖v‖ = 1} H where
  vec u := u.1
  norm_vec u := u.2

/-- A general bounded-window record family of window radius `W : ℕ`, assigning to each history
$\boldsymbol{\Omega} \in X^\infty$ and step $m \in \mathbb{N}$ a unit vector `vec Ω m ∈ H` that
depends only on coordinates $\{k \in \mathbb{N} : k \le m \land m \le k + W\}$. -/
structure BoundedWindowRecordFamily (W : ℕ) (X H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The step-$m$ record state $r_m(\boldsymbol{\Omega}) \in \mathcal{H}_{\mathrm{reg}}$. -/
  vec : History X → ℕ → H
  /-- Every record state has unit norm: $\|r_m(\boldsymbol{\Omega})\| = 1$. -/
  norm_vec : ∀ Ω m, ‖vec Ω m‖ = 1
  /-- Window locality: step $m$ depends only on coordinates $k$ with $k \le m \le k + W$. -/
  congr_window : ∀ {Ω Θ : History X} {m : ℕ},
    (∀ k : ℕ, k ≤ m → m ≤ k + W → Ω k = Θ k) → vec Ω m = vec Θ m

section BoundedWindow

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace BoundedWindowRecordFamily

variable {W : ℕ} (w : BoundedWindowRecordFamily W X H)

/-- The unit-vector record sequence $(r_m(\boldsymbol{\Omega}))_{m \ge 0}$ of a history under
`w`. -/
def recordSeq (Ω : History X) : RecordSeq H where
  vec m := w.vec Ω m
  norm_vec m := w.norm_vec Ω m

@[simp]
theorem recordSeq_vec (Ω : History X) (m : ℕ) :
    (w.recordSeq Ω).vec m = w.vec Ω m := by
  rfl

/-- Per-step windowed record fidelity
$F_m(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = |\langle r_m(\boldsymbol{\Omega}),
r_m(\boldsymbol{\Theta})\rangle|$. -/
noncomputable def stepFidelity (Ω Θ : History X) (m : ℕ) : ℝ :=
  pureFidelity (w.vec Ω m) (w.vec Θ m)

theorem stepFidelity_def (Ω Θ : History X) (m : ℕ) :
    w.stepFidelity Ω Θ m = pureFidelity (w.vec Ω m) (w.vec Θ m) := by
  rfl

/-- Per-step windowed record defect
$b_m(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = 1 - F_m(\boldsymbol{\Omega},
\boldsymbol{\Theta})$. -/
noncomputable def stepDefect (Ω Θ : History X) (m : ℕ) : ℝ :=
  1 - w.stepFidelity Ω Θ m

theorem stepDefect_def (Ω Θ : History X) (m : ℕ) :
    w.stepDefect Ω Θ m = 1 - w.stepFidelity Ω Θ m := by
  rfl

theorem stepDefect_nonneg (Ω Θ : History X) (m : ℕ) : 0 ≤ w.stepDefect Ω Θ m := by
  rw [w.stepDefect_def, w.stepFidelity_def]
  linarith [pureFidelity_le_one (w.norm_vec Ω m) (w.norm_vec Θ m)]

theorem stepDefect_le_one (Ω Θ : History X) (m : ℕ) : w.stepDefect Ω Θ m ≤ 1 := by
  rw [w.stepDefect_def, w.stepFidelity_def]
  linarith [pureFidelity_nonneg (w.vec Ω m) (w.vec Θ m)]

@[simp]
theorem stepDefect_self (Ω : History X) (m : ℕ) : w.stepDefect Ω Ω m = 0 := by
  rw [w.stepDefect_def, w.stepFidelity_def, pureFidelity_self (w.norm_vec Ω m), sub_self]

/-- Consistency rate $\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) =
\mathcal{E}(\{b_m(\boldsymbol{\Omega}, \boldsymbol{\Theta})\}_m)$ of a bounded-window record
family. -/
noncomputable def consistencyRate (Ω Θ : History X) : ℝ :=
  convergenceExponent (w.stepDefect Ω Θ)

theorem consistencyRate_def (Ω Θ : History X) :
    w.consistencyRate Ω Θ = convergenceExponent (w.stepDefect Ω Θ) := by
  rfl

theorem consistencyRate_eq_sectorUltrametric (Ω Θ : History X) :
    w.consistencyRate Ω Θ = sectorUltrametric (w.recordSeq Ω) (w.recordSeq Θ) := by
  rfl

@[simp]
theorem consistencyRate_self (Ω : History X) : w.consistencyRate Ω Ω = 0 :=
  sectorUltrametric_self (w.recordSeq Ω)

theorem consistencyRate_comm (Ω Θ : History X) :
    w.consistencyRate Ω Θ = w.consistencyRate Θ Ω :=
  sectorUltrametric_comm (w.recordSeq Ω) (w.recordSeq Θ)

theorem consistencyRate_nonneg (Ω Θ : History X) : 0 ≤ w.consistencyRate Ω Θ :=
  sectorUltrametric_nonneg (w.recordSeq Ω) (w.recordSeq Θ)

theorem consistencyRate_le_one (Ω Θ : History X) : w.consistencyRate Ω Θ ≤ 1 :=
  sectorUltrametric_le_one (w.recordSeq Ω) (w.recordSeq Θ)

/-- Strong triangle inequality for bounded-window consistency rates. -/
theorem consistencyRate_ultrametric (Ω Θ Ξ : History X) :
    w.consistencyRate Ω Ξ ≤ max (w.consistencyRate Ω Θ) (w.consistencyRate Θ Ξ) :=
  sectorUltrametric_ultrametric (w.recordSeq Ω) (w.recordSeq Θ) (w.recordSeq Ξ)

/-- Zero-rate equivalence relation $\boldsymbol{\Omega} \equiv_\delta \boldsymbol{\Theta}$ for a
bounded-window record family. -/
@[expose]
def DeltaEquiv (Ω Θ : History X) : Prop :=
  w.consistencyRate Ω Θ = 0

theorem deltaEquiv_equivalence : Equivalence w.DeltaEquiv where
  refl := w.consistencyRate_self
  symm h := by
    change w.consistencyRate _ _ = 0 at h ⊢
    rw [w.consistencyRate_comm, h]
  trans {Ω Θ Ξ} h₁ h₂ := by
    change w.consistencyRate _ _ = 0 at h₁ h₂ ⊢
    refine le_antisymm ?_ (w.consistencyRate_nonneg Ω Ξ)
    calc
      w.consistencyRate Ω Ξ ≤ max (w.consistencyRate Ω Θ) (w.consistencyRate Θ Ξ) :=
        w.consistencyRate_ultrametric Ω Θ Ξ
      _ = 0 := by rw [h₁, h₂, max_self]

/-- The `Setoid` on `History X` induced by `w.DeltaEquiv`. -/
@[expose]
def deltaSetoid : Setoid (History X) :=
  ⟨w.DeltaEquiv, w.deltaEquiv_equivalence⟩

theorem consistencyRate_congr {Ω₁ Ω₂ Θ₁ Θ₂ : History X}
    (hΩ : w.DeltaEquiv Ω₁ Ω₂) (hΘ : w.DeltaEquiv Θ₁ Θ₂) :
    w.consistencyRate Ω₁ Θ₁ = w.consistencyRate Ω₂ Θ₂ :=
  congr_of_ultrametric_zero w.consistencyRate_comm w.consistencyRate_nonneg
    w.consistencyRate_ultrametric hΩ hΘ

private def toUnitHistory (Ω : History X) : History {v : H // ‖v‖ = 1} :=
  fun m => ⟨w.vec Ω m, w.norm_vec Ω m⟩

end BoundedWindowRecordFamily

/-- Quotient space of histories modulo zero consistency rate for a bounded-window record family
`w : BoundedWindowRecordFamily W X H`. -/
abbrev BoundedWindowHistoryQuotient {W : ℕ} (w : BoundedWindowRecordFamily W X H) : Type _ :=
  Quotient w.deltaSetoid

namespace BoundedWindowHistoryQuotient

variable {W : ℕ} {w : BoundedWindowRecordFamily W X H}

noncomputable instance instDist {W : ℕ} (w : BoundedWindowRecordFamily W X H) :
    Dist (BoundedWindowHistoryQuotient w) where
  dist := Quotient.lift₂ w.consistencyRate fun _ _ _ _ h₁ h₂ => w.consistencyRate_congr h₁ h₂

@[simp]
theorem dist_mk {W : ℕ} (w : BoundedWindowRecordFamily W X H) (Ω Θ : History X) :
    dist (⟦Ω⟧ : BoundedWindowHistoryQuotient w) ⟦Θ⟧ = w.consistencyRate Ω Θ := by
  rfl

theorem dist_ultrametric (x y z : BoundedWindowHistoryQuotient w) :
    dist x z ≤ max (dist x y) (dist y z) := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  induction z using Quotient.ind
  exact w.consistencyRate_ultrametric _ _ _

theorem dist_nonneg' (x y : BoundedWindowHistoryQuotient w) : 0 ≤ dist x y := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact w.consistencyRate_nonneg _ _

theorem dist_le_one (x y : BoundedWindowHistoryQuotient w) : dist x y ≤ 1 := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact w.consistencyRate_le_one _ _

noncomputable instance instMetricSpace {W : ℕ} (w : BoundedWindowRecordFamily W X H) :
    MetricSpace (BoundedWindowHistoryQuotient w) where
  dist_self x := by
    induction x using Quotient.ind
    exact w.consistencyRate_self _
  dist_comm x y := by
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact w.consistencyRate_comm _ _
  dist_triangle x y z := by
    linarith [dist_ultrametric x y z, max_le_add_of_nonneg (dist_nonneg' x y) (dist_nonneg' y z)]
  eq_of_dist_eq_zero {x y} h := by
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact Quotient.sound h

end BoundedWindowHistoryQuotient

/-- Geometric block-boundary summability estimate: when $N_{l + 1} \ge 2^{l + 1}$
for all $l \in \mathbb{N}$, the $W$ hybrid boundary sites $m \in [N_{l + 1}, N_{l + 1} + W)$ at
each block interface satisfy
$\sum_{m \in [N_{l + 1}, N_{l + 1} + W)} (m + 1)^{-p} \le W \cdot 2^{-p(l + 1)}$ and are summable
over $l$ for every $p > 0$. -/
theorem boundedWindow_boundary_summable (W : ℕ) {N : ℕ → ℕ}
    (hN_pow : ∀ l : ℕ, 2 ^ (l + 1) ≤ N (l + 1)) {p : ℝ} (hp : 0 < p) :
    (∀ l : ℕ,
      (∑ m ∈ Finset.Ico (N (l + 1)) (N (l + 1) + W), ((m + 1 : ℕ) : ℝ) ^ (-p)) ≤
        (W : ℝ) * ((2 : ℝ) ^ (-p)) ^ (l + 1)) ∧
      Summable (fun l : ℕ =>
        ∑ m ∈ Finset.Ico (N (l + 1)) (N (l + 1) + W), ((m + 1 : ℕ) : ℝ) ^ (-p)) := by
  set q : ℝ := (2 : ℝ) ^ (-p)
  have hq_nn : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hp)
  have hbound : ∀ l : ℕ,
      (∑ m ∈ Finset.Ico (N (l + 1)) (N (l + 1) + W), ((m + 1 : ℕ) : ℝ) ^ (-p)) ≤
        (W : ℝ) * q ^ (l + 1) := by
    intro l
    have hpow_pos : (0 : ℝ) < ((2 ^ (l + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow (l + 1) 2 (by norm_num)
    have hterm : ∀ m ∈ Finset.Ico (N (l + 1)) (N (l + 1) + W),
        ((m + 1 : ℕ) : ℝ) ^ (-p) ≤ q ^ (l + 1) := by
      intro m hm
      have hm_ge : 2 ^ (l + 1) ≤ m + 1 := by
        have := (Finset.mem_Ico.mp hm).1
        have := hN_pow l
        omega
      have h1 : ((m + 1 : ℕ) : ℝ) ^ (-p) ≤ ((2 ^ (l + 1) : ℕ) : ℝ) ^ (-p) :=
        rpow_neg_le_of_base_le hpow_pos (by exact_mod_cast hm_ge) hp.le
      have h2 : ((2 ^ (l + 1) : ℕ) : ℝ) ^ (-p) = q ^ (l + 1) := by
        push_cast
        rw [← Real.rpow_natCast (2 : ℝ) (l + 1), ← Real.rpow_mul (by norm_num),
          mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rwa [h2] at h1
    calc
      ∑ m ∈ Finset.Ico (N (l + 1)) (N (l + 1) + W), ((m + 1 : ℕ) : ℝ) ^ (-p)
        ≤ ∑ _m ∈ Finset.Ico (N (l + 1)) (N (l + 1) + W), q ^ (l + 1) :=
          Finset.sum_le_sum hterm
      _ = (W : ℝ) * q ^ (l + 1) := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
  refine ⟨hbound, Summable.of_nonneg_of_le (fun l => Finset.sum_nonneg fun m _ =>
    Real.rpow_nonneg (cast_succ_pos' m).le _) hbound ?_⟩
  have hgeom : Summable (fun l : ℕ => ((W : ℝ) * q) * q ^ l) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).mul_left ((W : ℝ) * q)
  exact hgeom.congr fun l => by rw [pow_succ']; ring

/-- Fast-Cauchy block-pasting theorem for general bounded-window record families. -/
theorem BoundedWindowRecordFamily.exists_limit_of_fast_cauchy {W : ℕ}
    (w : BoundedWindowRecordFamily W X H) (Ω : ℕ → History X)
    (hfast : ∀ k : ℕ, w.consistencyRate (Ω k) (Ω (k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1)) :
    ∃ Ωstar : History X, ∀ k : ℕ, w.consistencyRate Ωstar (Ω k) ≤ (1 / 2 : ℝ) ^ k := by
  let rU := unitSphereRecordFamily H
  let ΩU : ℕ → History {v : H // ‖v‖ = 1} := fun k => w.toUnitHistory (Ω k)
  rcases exists_geometric_tail_blocks W rU ΩU hfast with
    ⟨N, hN0, hN_strict, hN_addW, hN_pow, htail⟩
  refine ⟨pastedHistory Ω N hN_strict, fun k => ?_⟩
  set Ωstar := pastedHistory Ω N hN_strict
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set p := (1 / 2 : ℝ) ^ k + ε
  have hp_gt : (1 / 2 : ℝ) ^ k < p := lt_add_of_pos_right _ hε
  have hp_pos : 0 < p := lt_trans (by positivity) hp_gt
  refine convergenceExponent_le_of_summable hp_pos.le ?_
  set g : ℕ → ℝ := fun m => w.stepDefect Ωstar (Ω k) m * ((m + 1 : ℕ) : ℝ) ^ (-p)
  have hg_nn : ∀ m, 0 ≤ g m := fun m =>
    mul_nonneg (w.stepDefect_nonneg _ _ m) (Real.rpow_nonneg (cast_succ_pos' m).le _)
  set q : ℝ := (2 : ℝ) ^ (-p)
  have hq_nn : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hN_pow' : ∀ l : ℕ, 2 ^ (l + 1) ≤ N (l + 1) := fun l =>
    le_trans (Nat.le_add_left _ W) (hN_pow l)
  obtain ⟨hbdry_le, _⟩ := boundedWindow_boundary_summable W hN_pow' hp_pos
  have hgeom_q : Summable (fun l : ℕ => (W : ℝ) * q ^ l) :=
    (summable_geometric_of_lt_one hq_nn
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hp_pos))).mul_left (W : ℝ)
  have hblock_le : ∀ l : ℕ,
      (∑ m ∈ Finset.Ico (N l) (N (l + 1)), g m) ≤
        (∑ m ∈ Finset.Ico (N l) (N (l + 1)),
          w.stepDefect (Ω l) (Ω k) m * ((m + 1 : ℕ) : ℝ) ^ (-p)) + (W : ℝ) * q ^ l := by
    intro l
    cases l with
    | zero =>
      have heq0 : ∀ m ∈ Finset.Ico (N 0) (N 1),
          g m = w.stepDefect (Ω 0) (Ω k) m * ((m + 1 : ℕ) : ℝ) ^ (-p) := by
        intro m hm
        dsimp [g]
        congr 1
        rw [w.stepDefect_def, w.stepDefect_def, w.stepFidelity_def, w.stepFidelity_def]
        have hvec : w.vec Ωstar m = w.vec (Ω 0) m := by
          refine w.congr_window fun j hj _ => ?_
          have hj_mem : j ∈ Finset.Ico (N 0) (N 1) := by
            rw [Finset.mem_Ico, hN0] at hm ⊢
            omega
          exact pastedHistory_eq_on_block Ω N hN_strict hj_mem
        rw [hvec]
      rw [Finset.sum_congr rfl heq0]
      exact le_add_of_nonneg_right (by positivity)
    | succ l' =>
      have hNW_le : N (l' + 1) + W ≤ N ((l' + 1) + 1) :=
        le_trans (Nat.add_le_add_left (Nat.le_succ W) _) (hN_addW (l' + 1))
      have hsplit : ∑ m ∈ Finset.Ico (N (l' + 1)) (N ((l' + 1) + 1)), g m =
          (∑ m ∈ Finset.Ico (N (l' + 1)) (N (l' + 1) + W), g m) +
            ∑ m ∈ Finset.Ico (N (l' + 1) + W) (N ((l' + 1) + 1)), g m :=
        (Finset.sum_Ico_consecutive g (Nat.le_add_right _ W) hNW_le).symm
      have hbdry_g : (∑ m ∈ Finset.Ico (N (l' + 1)) (N (l' + 1) + W), g m) ≤
          (W : ℝ) * q ^ (l' + 1) := by
        calc
          ∑ m ∈ Finset.Ico (N (l' + 1)) (N (l' + 1) + W), g m
            ≤ ∑ m ∈ Finset.Ico (N (l' + 1)) (N (l' + 1) + W), ((m + 1 : ℕ) : ℝ) ^ (-p) := by
              refine Finset.sum_le_sum fun m _ => ?_
              calc
                g m ≤ 1 * ((m + 1 : ℕ) : ℝ) ^ (-p) :=
                  mul_le_mul_of_nonneg_right (w.stepDefect_le_one _ _ m)
                    (Real.rpow_nonneg (cast_succ_pos' m).le _)
                _ = ((m + 1 : ℕ) : ℝ) ^ (-p) := one_mul _
          _ ≤ (W : ℝ) * q ^ (l' + 1) := hbdry_le l'
      have hinterior : ∀ m ∈ Finset.Ico (N (l' + 1) + W) (N ((l' + 1) + 1)),
          g m = w.stepDefect (Ω (l' + 1)) (Ω k) m * ((m + 1 : ℕ) : ℝ) ^ (-p) := by
        intro m hm
        dsimp [g]
        congr 1
        rw [w.stepDefect_def, w.stepDefect_def, w.stepFidelity_def, w.stepFidelity_def]
        have hvec : w.vec Ωstar m = w.vec (Ω (l' + 1)) m := by
          refine w.congr_window fun j hj hjmW => ?_
          have hj_mem : j ∈ Finset.Ico (N (l' + 1)) (N ((l' + 1) + 1)) := by
            rw [Finset.mem_Ico] at hm ⊢
            omega
          exact pastedHistory_eq_on_block Ω N hN_strict hj_mem
        rw [hvec]
      have hsub : Finset.Ico (N (l' + 1) + W) (N ((l' + 1) + 1)) ⊆
          Finset.Ico (N (l' + 1)) (N ((l' + 1) + 1)) :=
        Finset.Ico_subset_Ico_left (Nat.le_add_right _ W)
      have hint_le : (∑ m ∈ Finset.Ico (N (l' + 1) + W) (N ((l' + 1) + 1)), g m) ≤
          ∑ m ∈ Finset.Ico (N (l' + 1)) (N ((l' + 1) + 1)),
            w.stepDefect (Ω (l' + 1)) (Ω k) m * ((m + 1 : ℕ) : ℝ) ^ (-p) := by
        rw [Finset.sum_congr rfl hinterior]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
          mul_nonneg (w.stepDefect_nonneg _ _ m) (Real.rpow_nonneg (cast_succ_pos' m).le _)
      linarith
  refine summable_of_sum_range_le hg_nn
    (c := (∑ m ∈ Finset.range (N k), g m) +
      (∑' j : ℕ, 2 * (1 / 4 : ℝ) ^ j) + (∑' l : ℕ, (W : ℝ) * q ^ l)) fun n => ?_
  set L := max k n
  have hkL : k ≤ L := le_max_left k n
  have hn_le_NL : n ≤ N L := le_trans (le_max_right k n) (hN_strict.id_le L)
  have hIco_le : (∑ m ∈ Finset.Ico (N k) (N L), g m) ≤
      (∑' j : ℕ, 2 * (1 / 4 : ℝ) ^ j) + (∑' l : ℕ, (W : ℝ) * q ^ l) := by
    rw [sum_Ico_block_decomposition N hN_strict.monotone g k L hkL]
    calc
      ∑ l ∈ Finset.Ico k L, ∑ m ∈ Finset.Ico (N l) (N (l + 1)), g m
        ≤ ∑ l ∈ Finset.Ico k L,
            ((∑ m ∈ Finset.Ico (N l) (N (l + 1)),
              w.stepDefect (Ω l) (Ω k) m * ((m + 1 : ℕ) : ℝ) ^ (-p)) + (W : ℝ) * q ^ l) :=
          Finset.sum_le_sum fun l _ => hblock_le l
      _ = (∑ l ∈ Finset.Ico k L, ∑ m ∈ Finset.Ico (N l) (N (l + 1)),
            rU.stepDefect (ΩU l) (ΩU k) m * ((m + 1 : ℕ) : ℝ) ^ (-p)) +
          ∑ l ∈ Finset.Ico k L, (W : ℝ) * q ^ l :=
          Finset.sum_add_distrib
      _ ≤ (∑' j : ℕ, 2 * (1 / 4 : ℝ) ^ j) + (∑' l : ℕ, (W : ℝ) * q ^ l) :=
          add_le_add (sum_Ico_block_chain_le rU ΩU N hN_strict.monotone hp_gt htail hkL)
            (hgeom_q.sum_le_tsum (Finset.Ico k L) fun l _ => mul_nonneg (Nat.cast_nonneg W)
              (pow_nonneg hq_nn l))
  calc
    ∑ m ∈ Finset.range n, g m
      ≤ ∑ m ∈ Finset.range (N L), g m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn_le_NL) fun m _ _ => hg_nn m
    _ = (∑ m ∈ Finset.range (N k), g m) + (∑ m ∈ Finset.Ico (N k) (N L), g m) :=
        (Finset.sum_range_add_sum_Ico g (hN_strict.monotone hkL)).symm
    _ ≤ (∑ m ∈ Finset.range (N k), g m) +
        (∑' j : ℕ, 2 * (1 / 4 : ℝ) ^ j) + (∑' l : ℕ, (W : ℝ) * q ^ l) := by
        linarith

/-- Completeness of `BoundedWindowHistoryQuotient w` for any window radius `W`. -/
instance BoundedWindowHistoryQuotient.instCompleteSpace {W : ℕ}
    (w : BoundedWindowRecordFamily W X H) :
    CompleteSpace (BoundedWindowHistoryQuotient w) :=
  completeSpace_of_fast_cauchy (fun _ _ => BoundedWindowHistoryQuotient.dist_mk w _ _)
    w.exists_limit_of_fast_cauchy

theorem boundedWindowHistoryQuotient_complete {W : ℕ} (w : BoundedWindowRecordFamily W X H) :
    CompleteSpace (BoundedWindowHistoryQuotient w) :=
  inferInstance

end BoundedWindow

/-- A two-step windowed record family assigning an initial unit record vector
$r_0(\Omega_0) \in H$ at step $m = 0$ and a transition unit record vector
$r(\Omega_{m - 1}, \Omega_m) \in H$ at each step $m \ge 1$. -/
structure WindowedRecordFamily (X H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- Initial single-outcome record family $r_0 : X \to H$ at step $m = 0$. -/
  init : RecordFamily X H
  /-- Two-endpoint transition record family $r : X \times X \to H$ at steps $m \ge 1$. -/
  step : RecordFamily (X × X) H

section TwoStepWindow

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace WindowedRecordFamily

variable (w : WindowedRecordFamily X H)

/-- The step-$m$ record state of $\boldsymbol{\Omega}$ under a two-step windowed record family:
$r_0(\Omega_0)$ at $m = 0$ and $r(\Omega_{m - 1}, \Omega_m)$ at $m + 1$. -/
noncomputable def vec (Ω : History X) : ℕ → H
  | 0 => w.init.vec (Ω 0)
  | m + 1 => w.step.vec (Ω m, Ω (m + 1))

@[simp]
theorem vec_zero (Ω : History X) : w.vec Ω 0 = w.init.vec (Ω 0) := by
  rfl

@[simp]
theorem vec_succ (Ω : History X) (m : ℕ) :
    w.vec Ω (m + 1) = w.step.vec (Ω m, Ω (m + 1)) := by
  rfl

theorem norm_vec (Ω : History X) : ∀ m : ℕ, ‖w.vec Ω m‖ = 1
  | 0 => w.init.norm_vec (Ω 0)
  | m + 1 => w.step.norm_vec (Ω m, Ω (m + 1))

/-- Canonical embedding of a two-step `WindowedRecordFamily` as a `BoundedWindowRecordFamily` of
window radius $W = 1$. -/
noncomputable def toBoundedWindow : BoundedWindowRecordFamily 1 X H where
  vec := w.vec
  norm_vec := w.norm_vec
  congr_window {Ω Θ m} h := by
    cases m with
    | zero =>
      rw [vec_zero, vec_zero, h 0 le_rfl (by omega)]
    | succ m =>
      rw [vec_succ, vec_succ, h m (Nat.le_succ m) le_rfl, h (m + 1) le_rfl (by omega)]

/-- Per-step fidelity for a two-step windowed record family. -/
noncomputable def stepFidelity (Ω Θ : History X) (m : ℕ) : ℝ :=
  pureFidelity (w.vec Ω m) (w.vec Θ m)

theorem stepFidelity_def (Ω Θ : History X) (m : ℕ) :
    w.stepFidelity Ω Θ m = pureFidelity (w.vec Ω m) (w.vec Θ m) := by
  rfl

/-- Per-step defect for a two-step windowed record family. -/
noncomputable def stepDefect (Ω Θ : History X) (m : ℕ) : ℝ :=
  1 - w.stepFidelity Ω Θ m

theorem stepDefect_def (Ω Θ : History X) (m : ℕ) :
    w.stepDefect Ω Θ m = 1 - w.stepFidelity Ω Θ m := by
  rfl

/-- Consistency rate $\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta})$ of a two-step windowed
record family. -/
noncomputable def consistencyRate (Ω Θ : History X) : ℝ :=
  convergenceExponent (w.stepDefect Ω Θ)

theorem consistencyRate_def (Ω Θ : History X) :
    w.consistencyRate Ω Θ = convergenceExponent (w.stepDefect Ω Θ) := by
  rfl

theorem consistencyRate_eq_toBoundedWindow (Ω Θ : History X) :
    w.consistencyRate Ω Θ = w.toBoundedWindow.consistencyRate Ω Θ := by
  rfl

@[simp]
theorem consistencyRate_self (Ω : History X) : w.consistencyRate Ω Ω = 0 :=
  w.toBoundedWindow.consistencyRate_self Ω

theorem consistencyRate_comm (Ω Θ : History X) :
    w.consistencyRate Ω Θ = w.consistencyRate Θ Ω :=
  w.toBoundedWindow.consistencyRate_comm Ω Θ

theorem consistencyRate_nonneg (Ω Θ : History X) : 0 ≤ w.consistencyRate Ω Θ :=
  w.toBoundedWindow.consistencyRate_nonneg Ω Θ

theorem consistencyRate_le_one (Ω Θ : History X) : w.consistencyRate Ω Θ ≤ 1 :=
  w.toBoundedWindow.consistencyRate_le_one Ω Θ

/-- Strong triangle inequality for two-step windowed consistency rates. -/
theorem consistencyRate_ultrametric (Ω Θ Ξ : History X) :
    w.consistencyRate Ω Ξ ≤ max (w.consistencyRate Ω Θ) (w.consistencyRate Θ Ξ) :=
  w.toBoundedWindow.consistencyRate_ultrametric Ω Θ Ξ

/-- Zero-rate equivalence relation for a two-step windowed record family. -/
@[expose]
def DeltaEquiv (Ω Θ : History X) : Prop :=
  w.consistencyRate Ω Θ = 0

theorem deltaEquiv_equivalence : Equivalence w.DeltaEquiv :=
  w.toBoundedWindow.deltaEquiv_equivalence

/-- The `Setoid` on `History X` induced by `w.DeltaEquiv`. -/
@[expose]
def deltaSetoid : Setoid (History X) :=
  ⟨w.DeltaEquiv, w.deltaEquiv_equivalence⟩

theorem consistencyRate_congr {Ω₁ Ω₂ Θ₁ Θ₂ : History X}
    (hΩ : w.DeltaEquiv Ω₁ Ω₂) (hΘ : w.DeltaEquiv Θ₁ Θ₂) :
    w.consistencyRate Ω₁ Θ₁ = w.consistencyRate Ω₂ Θ₂ :=
  w.toBoundedWindow.consistencyRate_congr hΩ hΘ

/-- Fast-Cauchy block-pasting theorem for two-step windowed record families. -/
theorem exists_limit_of_fast_cauchy (Ω : ℕ → History X)
    (hfast : ∀ k : ℕ, w.consistencyRate (Ω k) (Ω (k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1)) :
    ∃ Ωstar : History X, ∀ k : ℕ, w.consistencyRate Ωstar (Ω k) ≤ (1 / 2 : ℝ) ^ k :=
  w.toBoundedWindow.exists_limit_of_fast_cauchy Ω hfast

end WindowedRecordFamily

/-- Quotient space of histories modulo zero consistency rate for a two-step windowed record family
`w : WindowedRecordFamily X H`. -/
abbrev WindowedHistoryQuotient (w : WindowedRecordFamily X H) : Type _ :=
  Quotient w.deltaSetoid

namespace WindowedHistoryQuotient

variable {w : WindowedRecordFamily X H}

noncomputable instance instDist (w : WindowedRecordFamily X H) :
    Dist (WindowedHistoryQuotient w) where
  dist := Quotient.lift₂ w.consistencyRate fun _ _ _ _ h₁ h₂ => w.consistencyRate_congr h₁ h₂

@[simp]
theorem dist_mk (w : WindowedRecordFamily X H) (Ω Θ : History X) :
    dist (⟦Ω⟧ : WindowedHistoryQuotient w) ⟦Θ⟧ = w.consistencyRate Ω Θ := by
  rfl

theorem dist_ultrametric (x y z : WindowedHistoryQuotient w) :
    dist x z ≤ max (dist x y) (dist y z) := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  induction z using Quotient.ind
  exact w.consistencyRate_ultrametric _ _ _

theorem dist_nonneg' (x y : WindowedHistoryQuotient w) : 0 ≤ dist x y := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact w.consistencyRate_nonneg _ _

theorem dist_le_one (x y : WindowedHistoryQuotient w) : dist x y ≤ 1 := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact w.consistencyRate_le_one _ _

noncomputable instance instMetricSpace (w : WindowedRecordFamily X H) :
    MetricSpace (WindowedHistoryQuotient w) where
  dist_self x := by
    induction x using Quotient.ind
    exact w.consistencyRate_self _
  dist_comm x y := by
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact w.consistencyRate_comm _ _
  dist_triangle x y z := by
    linarith [dist_ultrametric x y z, max_le_add_of_nonneg (dist_nonneg' x y) (dist_nonneg' y z)]
  eq_of_dist_eq_zero {x y} h := by
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact Quotient.sound h

/-- Completeness of the two-step windowed history quotient space `WindowedHistoryQuotient w`. -/
instance instCompleteSpace (w : WindowedRecordFamily X H) :
    CompleteSpace (WindowedHistoryQuotient w) :=
  completeSpace_of_fast_cauchy (fun _ _ => dist_mk w _ _) w.exists_limit_of_fast_cauchy

end WindowedHistoryQuotient

theorem windowedHistoryQuotient_complete (w : WindowedRecordFamily X H) :
    CompleteSpace (WindowedHistoryQuotient w) :=
  inferInstance

end TwoStepWindow

end Papers.arxiv_2609_37375
