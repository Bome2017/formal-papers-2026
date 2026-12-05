module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Enwerem, Saleh Kemal, John S.
   Baras, Calin Belta, "Belief-Informed Hybrid Control with Almost-Sure Target-Set Convergence",
   arXiv:2610.07674 (v1), https://arxiv.org/abs/2610.07674v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07674.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Bimanual Assembly Target Set and Rank-Based Progress Function

This module formalizes the bimanual robotic assembly state space, supervisory modes, relative
poses, completion residuals, target set, mode residuals, and rank-based progress function from
Section 5.2 of Enwerem, Kemal, Baras, and Belta (`arXiv:2610.07674v1`) under standard Lean axioms.

## Main declarations

- `AssemblyMode`, `modeRank`: supervisory mode $q = (q_c, \chi_H, \chi_P, \chi_L)$ with
  $q_c \in \{0, \ldots, 9\}$ and rank $r(q) = 9 - q_c$.
- `Pose3`, `relPosHP`, `relRotHP`, `rotError`: world poses $X_i = (R_i, p_i) \in SE(3)$,
  relative position $p_{HP} = R_H^T(p_P - p_H)$, relative rotation $R_{HP} = R_H^T R_P$,
  and rotation error $e_R = \arccos((\mathrm{tr} R_{HP} - 1)/2)$.
- `AssemblyState`, `completionResidual`, `completionScale`, `insertionPred`, `completionPred`,
  `assemblyTarget`: bimanual state, Table I residuals $c_1, \ldots, c_{10}$ and scales
  $\lambda_1, \ldots, \lambda_{10}$, predicates $g_{\mathrm{ins}}, g$, and target $\mathcal{A}$.
- `terminalResidual`, `trackingResidual`, `acquisitionResidual`, `transportResidual`,
  `modeResidual`: nonnegative residuals $Z_{\mathcal{A}}, T_q, A_i, Z_{\mathrm{tr}}, Z_q$.
- `assemblyProgress`, `assemblyProgress_nonneg`, `assemblyProgress_lt_ten`,
  `assemblyProgress_eq_zero_iff_mem_target`, `assemblyProgress_strict_drop_of_rank_lt`:
  rank-based progress $V(x, q) = r(q) + Z_q(x)/(1 + Z_q(x))$, $0 \le V < 10$,
  $V^{-1}(0) = \mathcal{A}$, and strict drop across rank-reducing resets.

## Source correspondence

- `main_arxiv.tex`: `AssemblyMode`, `modeRank`, `Pose3`,
  `relPosHP`, `relRotHP`, `rotError`, `AssemblyState`, `completionResidual`, `completionScale`,
  `insertionPred`, `completionPred`, `assemblyTarget`.
- `main_arxiv.tex` (`\label{eq:terminal-residual}`–`\label{eq:mode-residuals}`):
  `terminalResidual`, `trackingResidual`, `acquisitionResidual`,
  `transportResidual`, `modeResidual`, `assemblyProgress`,
  `assemblyProgress_eq_zero_iff_mem_target`, `assemblyProgress_strict_drop_of_rank_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_07674

open scoped Matrix

section ModesAndPose

/-- Supervisory mode $q = (q_c, \chi_H, \chi_P, \chi_L)$ with stage $q_c \in \{0, \ldots, 9\}$ and
latching binary housing-acquisition, part-acquisition, and lift flags. -/
structure AssemblyMode where
  /-- Ordered assembly stage $q_c \in \{0, \ldots, 9\}$. -/
  q_c : Fin 10
  /-- Housing-acquisition latching flag $\chi_H$. -/
  χ_H : Bool
  /-- Part-acquisition latching flag $\chi_P$. -/
  χ_P : Bool
  /-- Lift latching flag $\chi_L$. -/
  χ_L : Bool
  deriving DecidableEq, Repr

/-- Mode rank $r(q) = 9 - q_c \in \{0, \ldots, 9\}$. -/
def modeRank (q : AssemblyMode) : ℕ := 9 - q.q_c.val

lemma modeRank_le_nine (q : AssemblyMode) : modeRank q ≤ 9 := by simp [modeRank]

lemma modeRank_eq_zero_iff (q : AssemblyMode) : modeRank q = 0 ↔ q.q_c.val = 9 := by
  have hlt := q.q_c.isLt
  simp only [modeRank]
  omega

/-- World pose $X_i = (R_i, p_i)$ with $3 \times 3$ rotation matrix and position
in $\mathbb{R}^3$. -/
abbrev Pose3 := Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)

/-- Part position in the housing frame: $p_{HP} = R_H^T (p_P - p_H)$. -/
def relPosHP (X_H X_P : Pose3) : Fin 3 → ℝ := X_H.1ᵀ.mulVec (X_P.2 - X_H.2)

/-- Relative orientation of the part in the housing frame: $R_{HP} = R_H^T R_P$. -/
def relRotHP (X_H X_P : Pose3) : Matrix (Fin 3) (Fin 3) ℝ := X_H.1ᵀ * X_P.1

/-- Geodesic rotation error $e_R = \arccos((\mathrm{tr} R_{HP} - 1) / 2)$ relative to $I_3$. -/
noncomputable def rotError (R_HP : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.arccos ((Matrix.trace R_HP - 1) / 2)

lemma rotError_nonneg (R_HP : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ rotError R_HP :=
  Real.arccos_nonneg _

@[simp]
lemma rotError_one : rotError 1 = 0 := by
  simp only [rotError, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- Euclidean $\ell^2$ norm $\|v\|_2 = \sqrt{v_0^2 + v_1^2 + v_2^2}$ on $\mathbb{R}^3$. -/
noncomputable def vec3Norm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ j : Fin 3, v j ^ 2)

lemma vec3Norm_nonneg (v : Fin 3 → ℝ) : 0 ≤ vec3Norm v := Real.sqrt_nonneg _

@[simp]
lemma vec3Norm_zero : vec3Norm 0 = 0 := by simp [vec3Norm]

end ModesAndPose

section CompletionAndTarget

/-- Complete bimanual assembly state $s = (x, q)$ combining world poses, twists, contact counts
and forces, hand–assembly clearance, masses, dwell/guard/contact-loss clocks, normalized phase,
actuated joint coordinates and limits, and the discrete supervisory mode. -/
structure AssemblyState where
  /-- World pose $X_P = (R_P, p_P)$ of the part. -/
  X_P : Pose3
  /-- World pose $X_H = (R_H, p_H)$ of the housing. -/
  X_H : Pose3
  /-- World-expressed linear velocity $v_P \in \mathbb{R}^3$ of the part. -/
  v_P : Fin 3 → ℝ
  /-- World-expressed linear velocity $v_H \in \mathbb{R}^3$ of the housing. -/
  v_H : Fin 3 → ℝ
  /-- World-expressed angular velocity $\omega_P \in \mathbb{R}^3$ of the part. -/
  ω_P : Fin 3 → ℝ
  /-- World-expressed angular velocity $\omega_H \in \mathbb{R}^3$ of the housing. -/
  ω_H : Fin 3 → ℝ
  /-- Hand contact count $N_P$ on the part. -/
  N_P : ℕ
  /-- Hand contact count $N_H$ on the housing. -/
  N_H : ℕ
  /-- Summed hand-contact force magnitude $L_P$ (N) on the part. -/
  L_P : ℝ
  /-- Summed hand-contact force magnitude $L_H$ (N) on the housing. -/
  L_H : ℝ
  /-- Upward table force $F_P$ (N) on the part. -/
  F_P : ℝ
  /-- Upward table force $F_H$ (N) on the housing. -/
  F_H : ℝ
  /-- Minimum hand–assembly clearance $d_{\mathrm{hand}}$ (m). -/
  d_hand : ℝ
  /-- Part mass $m_P$ (kg). -/
  m_P : ℝ
  /-- Housing mass $m_H$ (kg). -/
  m_H : ℝ
  /-- Terminal dwell clock $z \in [0, T_d]$ (s). -/
  z : ℝ
  /-- Forward guard accumulation clock $\tau_g \ge 0$ (s). -/
  τ_g : ℝ
  /-- Part contact-loss clock $d_P \ge 0$ (s). -/
  d_P : ℝ
  /-- Housing contact-loss clock $d_H \ge 0$ (s). -/
  d_H : ℝ
  /-- Normalized trajectory phase $\sigma \in [0, 1]$. -/
  σ : ℝ
  /-- Actuated joint coordinates $q_a \in \mathbb{R}^{26}$. -/
  q_a : Fin 26 → ℝ
  /-- Lower actuated joint limits $q_a^- \in \mathbb{R}^{26}$. -/
  q_a_minus : Fin 26 → ℝ
  /-- Upper actuated joint limits $q_a^+ \in \mathbb{R}^{26}$. -/
  q_a_plus : Fin 26 → ℝ
  /-- Discrete supervisory mode $q = (q_c, \chi_H, \chi_P, \chi_L)$. -/
  q : AssemblyMode

/-- Desired relative part-in-housing position $p_* = (-0.0975, 0, 0)\,\mathrm{m}$. -/
def pStar : Fin 3 → ℝ := ![-0.0975, 0, 0]

/-- Component-wise insertion tolerances $\epsilon_p = (0.003, 0.003, 0.002)\,\mathrm{m}$. -/
def epsP : Fin 3 → ℝ := ![0.003, 0.003, 0.002]

/-- Terminal dwell duration $T_d = 2\,\mathrm{s}$. -/
def T_d : ℝ := 2

/-- Standard gravitational acceleration $g_0 = 9.81\,\mathrm{m/s^2}$. -/
def g₀ : ℝ := 9.81

/-- Total upward table support force $F_{\mathrm{table}} = F_P + F_H$. -/
def FTable (s : AssemblyState) : ℝ := s.F_P + s.F_H

/-- Half-weight table load threshold $F_* = 0.5 (m_P + m_H) g_0$. -/
def FStar (s : AssemblyState) : ℝ := 0.5 * (s.m_P + s.m_H) * g₀

/-- Hand-acquisition contact predicate $H_i = (N_i \ge 2) \land (L_i \ge 0.2\,\mathrm{N})$. -/
def handContact (N : ℕ) (L : ℝ) : Prop := 2 ≤ N ∧ 0.2 ≤ L

/-- The 10 completion residuals $c_1(s), \ldots, c_{10}(s)$ from Table I (`tab:completion`). -/
noncomputable def completionResidual (s : AssemblyState) (j : Fin 10) : ℝ :=
  let pHP := relPosHP s.X_H s.X_P
  let eR := rotError (relRotHP s.X_H s.X_P)
  match j.val with
  | 0 => |pHP 0 - pStar 0| - epsP 0
  | 1 => |pHP 1 - pStar 1| - epsP 1
  | 2 => |pHP 2 - pStar 2| - epsP 2
  | 3 => eR - 0.06
  | 4 => vec3Norm s.v_P - 0.005
  | 5 => vec3Norm s.v_H - 0.005
  | 6 => vec3Norm s.ω_P - 0.05
  | 7 => vec3Norm s.ω_H - 0.05
  | 8 => 0.005 - s.d_hand
  | _ => FStar s - FTable s

/-- Normalization scales $\lambda_1, \ldots, \lambda_{10}$ from Table I (`tab:completion`). -/
def completionScale (s : AssemblyState) (j : Fin 10) : ℝ :=
  match j.val with
  | 0 => 0.1
  | 1 => 0.05
  | 2 => 0.05
  | 3 => 0.2
  | 4 => 0.1
  | 5 => 0.1
  | 6 => 1
  | 7 => 1
  | 8 => 0.005
  | _ => FStar s

lemma completionScale_pos {s : AssemblyState} (hF : 0 < FStar s) (j : Fin 10) :
    0 < completionScale s j := by
  fin_cases j <;> simp [completionScale] <;> linarith

/-- Geometric insertion predicate $g_{\mathrm{ins}}(s)$ (rows 1–4 of Table I). -/
def insertionPred (s : AssemblyState) : Prop :=
  ∀ j : Fin 4, completionResidual s ⟨j.val, by omega⟩ ≤ 0

/-- Full assembly completion predicate $g(s)$ (all 10 rows of Table I). -/
def completionPred (s : AssemblyState) : Prop :=
  ∀ j : Fin 10, completionResidual s j ≤ 0

lemma completionPred_imp_insertionPred {s : AssemblyState} (hg : completionPred s) :
    insertionPred s :=
  fun j ↦ hg ⟨j.val, by omega⟩

/-- Bimanual assembly target set $\mathcal{A} = \{s : g(s),\ z = T_d,\ r(q) = 0,\
\chi_H = \chi_P = \chi_L = 1\}$ (`eq:assemblytarget`). -/
def assemblyTarget : Set AssemblyState :=
  {s | completionPred s ∧ s.z = T_d ∧ modeRank s.q = 0 ∧
    s.q.χ_H = true ∧ s.q.χ_P = true ∧ s.q.χ_L = true}

@[simp]
lemma mem_assemblyTarget_iff (s : AssemblyState) :
    s ∈ assemblyTarget ↔ completionPred s ∧ s.z = T_d ∧ modeRank s.q = 0 ∧
      s.q.χ_H = true ∧ s.q.χ_P = true ∧ s.q.χ_L = true :=
  Iff.rfl

end CompletionAndTarget

section ResidualsAndProgress

/-- Positive part $[x]_+ = \max\{x, 0\}$. -/
def posPart (x : ℝ) : ℝ := max x 0

@[simp]
lemma posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

@[simp]
lemma posPart_eq_zero_iff (x : ℝ) : posPart x = 0 ↔ x ≤ 0 := max_eq_right_iff

/-- Indicator real value $\chi \in \{0, 1\}$ for a Boolean supervisory flag. -/
def flagToReal (b : Bool) : ℝ := if b then 1 else 0

lemma one_sub_flagToReal_sq_eq_zero_iff (b : Bool) :
    (1 - flagToReal b) ^ 2 = 0 ↔ b = true := by
  cases b <;> simp [flagToReal]

/-- Terminal completion residual $Z_{\mathcal{A}}(s)$ (`eq:terminal-residual`). -/
noncomputable def terminalResidual (s : AssemblyState) : ℝ :=
  (∑ j : Fin 10, (posPart (completionResidual s j) / completionScale s j) ^ 2) +
    (1 - s.z / T_d) ^ 2 +
    (1 - flagToReal s.q.χ_H) ^ 2 +
    (1 - flagToReal s.q.χ_P) ^ 2 +
    (1 - flagToReal s.q.χ_L) ^ 2

lemma terminalResidual_nonneg (s : AssemblyState) : 0 ≤ terminalResidual s := by
  unfold terminalResidual
  positivity

/-- Under $F_*(s) > 0$, $Z_{\mathcal{A}}(s) = 0$ iff $g(s)$ holds, $z = T_d$, and
$\chi_H = \chi_P = \chi_L = 1$. -/
theorem terminalResidual_eq_zero_iff {s : AssemblyState} (hF : 0 < FStar s) :
    terminalResidual s = 0 ↔
      completionPred s ∧ s.z = T_d ∧
        s.q.χ_H = true ∧ s.q.χ_P = true ∧ s.q.χ_L = true := by
  unfold terminalResidual
  have hsum_nonneg :
      0 ≤ ∑ j : Fin 10, (posPart (completionResidual s j) / completionScale s j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  constructor
  · intro hzero
    have h1 : ∑ j : Fin 10, (posPart (completionResidual s j) / completionScale s j) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - s.z / T_d), sq_nonneg (1 - flagToReal s.q.χ_H),
        sq_nonneg (1 - flagToReal s.q.χ_P), sq_nonneg (1 - flagToReal s.q.χ_L)]
    have hz : (1 - s.z / T_d) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - flagToReal s.q.χ_H), sq_nonneg (1 - flagToReal s.q.χ_P),
        sq_nonneg (1 - flagToReal s.q.χ_L)]
    have hH : (1 - flagToReal s.q.χ_H) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - s.z / T_d), sq_nonneg (1 - flagToReal s.q.χ_P),
        sq_nonneg (1 - flagToReal s.q.χ_L)]
    have hP : (1 - flagToReal s.q.χ_P) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - s.z / T_d), sq_nonneg (1 - flagToReal s.q.χ_H),
        sq_nonneg (1 - flagToReal s.q.χ_L)]
    have hL : (1 - flagToReal s.q.χ_L) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - s.z / T_d), sq_nonneg (1 - flagToReal s.q.χ_H),
        sq_nonneg (1 - flagToReal s.q.χ_P)]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)] at h1
    refine ⟨fun j ↦ ?_, ?_, ?_, ?_, ?_⟩
    · have hj := h1 j (Finset.mem_univ j)
      rw [sq_eq_zero_iff, div_eq_zero_iff] at hj
      rcases hj with hpos | hscale
      · exact (posPart_eq_zero_iff _).mp hpos
      · exact absurd hscale (completionScale_pos hF j).ne'
    · rw [sq_eq_zero_iff, sub_eq_zero, eq_comm, div_eq_one_iff_eq (by norm_num [T_d])] at hz
      exact hz
    · exact (one_sub_flagToReal_sq_eq_zero_iff _).mp hH
    · exact (one_sub_flagToReal_sq_eq_zero_iff _).mp hP
    · exact (one_sub_flagToReal_sq_eq_zero_iff _).mp hL
  · rintro ⟨hg, hz, hH, hP, hL⟩
    have h1 : ∑ j : Fin 10, (posPart (completionResidual s j) / completionScale s j) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [(posPart_eq_zero_iff _).mpr (hg j), zero_div, sq, zero_mul]
    rw [h1, hz, div_self (by norm_num [T_d]), sub_self,
      (one_sub_flagToReal_sq_eq_zero_iff _).mpr hH,
      (one_sub_flagToReal_sq_eq_zero_iff _).mpr hP,
      (one_sub_flagToReal_sq_eq_zero_iff _).mpr hL]
    norm_num

/-- Joint-reference tracking and guard-clock residual $T_q(s)$ (`eq:tracking-residual`). -/
noncomputable def trackingResidual (q_a_ref : Fin 10 → Fin 26 → ℝ) (s : AssemblyState) : ℝ :=
  (1 / 26 : ℝ) *
      (∑ j : Fin 26,
        ((s.q_a j - q_a_ref s.q.q_c j) / (s.q_a_plus j - s.q_a_minus j)) ^ 2) +
    (1 - min (s.τ_g / 0.04) 1) ^ 2

lemma trackingResidual_nonneg (q_a_ref : Fin 10 → Fin 26 → ℝ) (s : AssemblyState) :
    0 ≤ trackingResidual q_a_ref s :=
  add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)

/-- Hand-acquisition residual $A_i$ (`eq:acquisition-residual`). -/
noncomputable def acquisitionResidual (N : ℕ) (L : ℝ) (v ω : Fin 3 → ℝ) : ℝ :=
  (posPart (2 - (N : ℝ)) / 2) ^ 2 + (posPart (0.2 - L) / 0.2) ^ 2 +
    (posPart (vec3Norm v - 0.05) / 0.05) ^ 2 + (posPart (vec3Norm ω - 0.5) / 0.5) ^ 2

lemma acquisitionResidual_nonneg (N : ℕ) (L : ℝ) (v ω : Fin 3 → ℝ) :
    0 ≤ acquisitionResidual N L v ω :=
  add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (sq_nonneg _)

/-- Transfer/alignment pose residual $Z_{\mathrm{tr}}(z_{\mathrm{ref}})$
(`eq:transport-residual`). -/
noncomputable def transportResidual (z_ref : ℝ) (s : AssemblyState) : ℝ :=
  let pHP := relPosHP s.X_H s.X_P
  let eR := rotError (relRotHP s.X_H s.X_P)
  ((pHP 0 + 0.1675) / 0.07) ^ 2 + (pHP 1 / 0.05) ^ 2 +
    ((pHP 2 - z_ref) / 0.06) ^ 2 + (eR / 0.2) ^ 2

lemma transportResidual_nonneg (z_ref : ℝ) (s : AssemblyState) :
    0 ≤ transportResidual z_ref s :=
  add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (sq_nonneg _)

/-- Mode-dependent nonnegative residual $Z_q(x)$ (`eq:mode-residuals`) for
$q_c \in \{0, \ldots, 9\}$. -/
noncomputable def modeResidual (q_a_ref : Fin 10 → Fin 26 → ℝ) (s : AssemblyState) : ℝ :=
  match s.q.q_c.val with
  | 0 => trackingResidual q_a_ref s + acquisitionResidual s.N_H s.L_H s.v_H s.ω_H
  | 1 => trackingResidual q_a_ref s + acquisitionResidual s.N_P s.L_P s.v_P s.ω_P
  | 2 =>
    trackingResidual q_a_ref s +
      (posPart (-0.4441 - s.X_P.2 2) / 0.06) ^ 2 + (posPart (s.F_P - 0.12) / 1.2) ^ 2
  | 3 => trackingResidual q_a_ref s + transportResidual 0.06 s
  | 4 => trackingResidual q_a_ref s + transportResidual 0 s
  | 5 | 7 => trackingResidual q_a_ref s + terminalResidual s
  | 6 =>
    trackingResidual q_a_ref s + terminalResidual s + (s.L_P / 0.2) ^ 2 + (s.L_H / 0.2) ^ 2
  | _ => terminalResidual s

@[simp]
lemma modeResidual_of_q_c_eq_nine (q_a_ref : Fin 10 → Fin 26 → ℝ) {s : AssemblyState}
    (hq : s.q.q_c.val = 9) :
    modeResidual q_a_ref s = terminalResidual s := by
  simp [modeResidual, hq]

/-- Every mode residual $Z_q(x)$ is nonnegative. -/
theorem modeResidual_nonneg (q_a_ref : Fin 10 → Fin 26 → ℝ) (s : AssemblyState) :
    0 ≤ modeResidual q_a_ref s := by
  unfold modeResidual
  have hlt : s.q.q_c.val < 10 := s.q.q_c.isLt
  generalize s.q.q_c.val = qc at hlt ⊢
  interval_cases qc
  · exact add_nonneg (trackingResidual_nonneg _ _) (acquisitionResidual_nonneg _ _ _ _)
  · exact add_nonneg (trackingResidual_nonneg _ _) (acquisitionResidual_nonneg _ _ _ _)
  · exact add_nonneg (add_nonneg (trackingResidual_nonneg _ _) (sq_nonneg _)) (sq_nonneg _)
  · exact add_nonneg (trackingResidual_nonneg _ _) (transportResidual_nonneg _ _)
  · exact add_nonneg (trackingResidual_nonneg _ _) (transportResidual_nonneg _ _)
  · exact add_nonneg (trackingResidual_nonneg _ _) (terminalResidual_nonneg _)
  · exact add_nonneg
      (add_nonneg (add_nonneg (trackingResidual_nonneg _ _) (terminalResidual_nonneg _))
        (sq_nonneg _))
      (sq_nonneg _)
  · exact add_nonneg (trackingResidual_nonneg _ _) (terminalResidual_nonneg _)
  · exact terminalResidual_nonneg _
  · exact terminalResidual_nonneg _

/-- Rank-based assembly progress function $V(x, q) = r(q) + \frac{Z_q(x)}{1 + Z_q(x)}$
(`eq:rank-progress`). -/
noncomputable def assemblyProgress (q_a_ref : Fin 10 → Fin 26 → ℝ) (s : AssemblyState) : ℝ :=
  (modeRank s.q : ℝ) + modeResidual q_a_ref s / (1 + modeResidual q_a_ref s)

lemma assemblyProgress_def (q_a_ref : Fin 10 → Fin 26 → ℝ) (s : AssemblyState) :
    assemblyProgress q_a_ref s =
      (modeRank s.q : ℝ) + modeResidual q_a_ref s / (1 + modeResidual q_a_ref s) := by
  unfold assemblyProgress
  rfl

/-- Lower rank bound $r(q) \le V(x, q)$. -/
theorem modeRank_le_assemblyProgress (q_a_ref : Fin 10 → Fin 26 → ℝ) (s : AssemblyState) :
    (modeRank s.q : ℝ) ≤ assemblyProgress q_a_ref s := by
  have hZ := modeResidual_nonneg q_a_ref s
  have hfrac : 0 ≤ modeResidual q_a_ref s / (1 + modeResidual q_a_ref s) :=
    div_nonneg hZ (by linarith)
  linarith [assemblyProgress_def q_a_ref s]

/-- Upper rank band bound $V(x, q) < r(q) + 1$. -/
theorem assemblyProgress_lt_modeRank_add_one (q_a_ref : Fin 10 → Fin 26 → ℝ) (s : AssemblyState) :
    assemblyProgress q_a_ref s < (modeRank s.q : ℝ) + 1 := by
  have hZ := modeResidual_nonneg q_a_ref s
  have hfrac : modeResidual q_a_ref s / (1 + modeResidual q_a_ref s) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith [assemblyProgress_def q_a_ref s]

/-- Nonnegativity $0 \le V(x, q)$ (`eq:rank-progress`). -/
theorem assemblyProgress_nonneg (q_a_ref : Fin 10 → Fin 26 → ℝ) (s : AssemblyState) :
    0 ≤ assemblyProgress q_a_ref s :=
  le_trans (Nat.cast_nonneg _) (modeRank_le_assemblyProgress q_a_ref s)

/-- Strict upper bound $V(x, q) < 10$ (`eq:rank-progress`). -/
theorem assemblyProgress_lt_ten (q_a_ref : Fin 10 → Fin 26 → ℝ) (s : AssemblyState) :
    assemblyProgress q_a_ref s < 10 := by
  have hrank : (modeRank s.q : ℝ) ≤ 9 := by exact_mod_cast modeRank_le_nine s.q
  linarith [assemblyProgress_lt_modeRank_add_one q_a_ref s]

/-- Zero-level set characterization $V^{-1}(0) = \mathcal{A}$ (Section 5.2.5): under
$F_*(s) > 0$, the progress function vanishes if and only if $s \in \mathcal{A}$. -/
theorem assemblyProgress_eq_zero_iff_mem_target (q_a_ref : Fin 10 → Fin 26 → ℝ)
    {s : AssemblyState} (hF : 0 < FStar s) :
    assemblyProgress q_a_ref s = 0 ↔ s ∈ assemblyTarget := by
  have hZ := modeResidual_nonneg q_a_ref s
  have hrank_nonneg : (0 : ℝ) ≤ (modeRank s.q : ℝ) := Nat.cast_nonneg _
  have hfrac_nonneg : 0 ≤ modeResidual q_a_ref s / (1 + modeResidual q_a_ref s) :=
    div_nonneg hZ (by linarith)
  constructor
  · intro hV0
    rw [assemblyProgress_def] at hV0
    have hrank0_real : (modeRank s.q : ℝ) = 0 := by linarith
    have hfrac0 : modeResidual q_a_ref s / (1 + modeResidual q_a_ref s) = 0 := by linarith
    have hrank0 : modeRank s.q = 0 := Nat.cast_eq_zero.mp hrank0_real
    have hqc9 : s.q.q_c.val = 9 := (modeRank_eq_zero_iff s.q).mp hrank0
    have hZ0 : modeResidual q_a_ref s = 0 := by
      rw [div_eq_zero_iff] at hfrac0
      rcases hfrac0 with h1 | h2
      · exact h1
      · linarith
    rw [modeResidual_of_q_c_eq_nine q_a_ref hqc9, terminalResidual_eq_zero_iff hF] at hZ0
    rcases hZ0 with ⟨hg, hz, hH, hP, hL⟩
    exact ⟨hg, hz, hrank0, hH, hP, hL⟩
  · rintro ⟨hg, hz, hrank0, hH, hP, hL⟩
    have hqc9 : s.q.q_c.val = 9 := (modeRank_eq_zero_iff s.q).mp hrank0
    have hZ0 : modeResidual q_a_ref s = 0 := by
      rw [modeResidual_of_q_c_eq_nine q_a_ref hqc9, terminalResidual_eq_zero_iff hF]
      exact ⟨hg, hz, hH, hP, hL⟩
    rw [assemblyProgress_def, hrank0, hZ0]
    simp

/-- Strict rank-reducing reset drop (Section 5.2.5): whenever a reset strictly reduces the mode
rank ($r(q^+) < r(q)$), the progress function satisfies
$V(x^+, q^+) < r(q^+) + 1 \le r(q) \le V(x, q)$. -/
theorem assemblyProgress_strict_drop_of_rank_lt (q_a_ref : Fin 10 → Fin 26 → ℝ)
    {s s' : AssemblyState} (hr : modeRank s'.q < modeRank s.q) :
    assemblyProgress q_a_ref s' < (modeRank s'.q : ℝ) + 1 ∧
      (modeRank s'.q : ℝ) + 1 ≤ (modeRank s.q : ℝ) ∧
      (modeRank s.q : ℝ) ≤ assemblyProgress q_a_ref s := by
  refine ⟨assemblyProgress_lt_modeRank_add_one q_a_ref s', ?_,
    modeRank_le_assemblyProgress q_a_ref s⟩
  have hnat : modeRank s'.q + 1 ≤ modeRank s.q := hr
  exact_mod_cast hnat

/-- Strict decrease $V(x^+, q^+) < V(x, q)$ across any rank-reducing reset. -/
theorem assemblyProgress_lt_of_rank_lt (q_a_ref : Fin 10 → Fin 26 → ℝ)
    {s s' : AssemblyState} (hr : modeRank s'.q < modeRank s.q) :
    assemblyProgress q_a_ref s' < assemblyProgress q_a_ref s := by
  obtain ⟨h1, h2, h3⟩ := assemblyProgress_strict_drop_of_rank_lt q_a_ref hr
  linarith

/-- Non-vacuity witness: the assembly target set $\mathcal{A}$ is nonempty and admits a state
with positive gravitational half-weight $F_*(s) > 0$ and $V(x, q) = 0$. -/
theorem exists_mem_assemblyTarget (q_a_ref : Fin 10 → Fin 26 → ℝ) :
    ∃ s ∈ assemblyTarget, 0 < FStar s ∧ assemblyProgress q_a_ref s = 0 := by
  let s : AssemblyState :=
    { X_P := (1, pStar), X_H := (1, 0), v_P := 0, v_H := 0, ω_P := 0, ω_H := 0,
      N_P := 2, N_H := 2, L_P := 0, L_H := 0, F_P := 0, F_H := 0.5 * (0.12 + 0.35) * g₀,
      d_hand := 0.05, m_P := 0.12, m_H := 0.35, z := T_d, τ_g := 0, d_P := 0, d_H := 0, σ := 1,
      q_a := 0, q_a_minus := fun _ ↦ -1, q_a_plus := fun _ ↦ 1,
      q := ⟨⟨9, by decide⟩, true, true, true⟩ }
  have hpHP : relPosHP s.X_H s.X_P = pStar := by simp [s, relPosHP]
  have hRHP : relRotHP s.X_H s.X_P = 1 := by simp [s, relRotHP]
  have hF : 0 < FStar s := by simp only [s, FStar, g₀]; norm_num
  have hg : completionPred s := by
    intro j
    fin_cases j <;> simp [completionResidual, hpHP, hRHP, epsP, FStar, FTable, s] <;> norm_num
  have hs_mem : s ∈ assemblyTarget :=
    ⟨hg, rfl, by simp [s, modeRank], rfl, rfl, rfl⟩
  exact ⟨s, hs_mem, hF, (assemblyProgress_eq_zero_iff_mem_target q_a_ref hF).mpr hs_mem⟩

end ResidualsAndProgress

end Papers.arxiv_2610_07674
