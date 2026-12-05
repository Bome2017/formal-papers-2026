module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Marieke Heidema, Henk J. van
   Waarde, "Robust stabilization of discrete-time linear systems requires nonlinear dynamic
   feedback", arXiv:2608.19010, https://arxiv.org/abs/2608.19010. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19010.QuadraticStabilization

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Nonlinear Dynamic State-Feedback Stabilization of Uncertain Linear Systems

This module formalizes the nonlinear switching dynamic state-feedback synthesis and the complete
characterization of robust stabilization and robust $\alpha$-exponential stabilization for compact
sets of discrete-time linear time-invariant (LTI) systems $x(t + 1) = A x(t) + B u(t)$ on
canonical Euclidean state spaces `EuclideanSpace ℝ (Fin n)`.

Specifically, building on `Papers.arxiv_2608_19010.quadStabRadius`,
`Papers.arxiv_2608_19010.matrixPairBall`, and
`Matrix.IsDiskStabilizable`, we establish:

* **Finite Loewner-normalized quadratic-stabilizability coverings**: every compact subset
  $\Sigma_{\mathrm{pk}} \subseteq \Sigma_{\mathrm{stab}}(\alpha)$ with $\alpha \in (0, 1]$ admits
  $q > 0$ and matrices $P_i \ge I$, $K_i \in \mathbb{R}^{m \times n}$ ($i \in \mathrm{Fin}\,q$)
  such that each $(A, B) \in \Sigma_{\mathrm{pk}}$ satisfies
  $\alpha^2 P_i - (A + B K_i)^\top P_i (A + B K_i) \ge I$ for some $i$
  (`Papers.arxiv_2608_19010.exists_finite_loewner_cover`).
* **Nonlinear switching dynamic state-feedback controller ($p = 2$)**: the discrete-time mode
  selector `Papers.arxiv_2608_19010.switchingIndex` and 1-based mode map
  `Papers.arxiv_2608_19010.switchingMode` implementing
  the falsification-based cyclic switching rule $\phi : \mathbb{R}^n \times \mathbb{R}^2 \to
  \{1, \dots, q\}$, together with the two-state controller update
  `Papers.arxiv_2608_19010.switchingCtrlUpdate`
  and control law `Papers.arxiv_2608_19010.switchingCtrlInput`.
* **Uniform closed-loop boundedness and $\alpha$-exponential decay**: for every $\alpha \in (0, 1]$
  and any compact uncertainty set $\Sigma_{\mathrm{pk}}$ equipped with a finite Loewner-normalized
  Lyapunov-gain cover $(P_i, K_i)$, the switching dynamic controller achieves trajectory-wise
  controller-state boundedness and uniform $\alpha$-exponential plant decay across
  $\Sigma_{\mathrm{pk}}$
  (`Papers.arxiv_2608_19010.hasBoundedCtrlStateOn_and_hasAlphaExpDecayOn_switching`).
* **Necessary and sufficient conditions for robust dynamic stabilization**: Popov–Belevitch–Hautus
  left-eigenvector necessity
  (`Papers.arxiv_2608_19010.EnablesRobustAlphaExpStabilization.subset_alphaStabilizableSet` and
  `Papers.arxiv_2608_19010.EnablesRobustStabilization.subset_stabilizableSet`, requiring no
  compactness), exact
  equivalence between robust $\alpha$-exponential stabilization and
  $\Sigma_{\mathrm{pk}} \subseteq \Sigma_{\mathrm{stab}}(\alpha)$ on compact sets
  (`Papers.arxiv_2608_19010.enablesRobustAlphaExpStabilization_iff_subset`), and the three-way
  equivalence between
  robust stabilization, robust exponential stabilization, and $\Sigma_{\mathrm{pk}} \subseteq
  \Sigma_{\mathrm{stab}}$ (`Papers.arxiv_2608_19010.enablesRobustStabilization_tfae`).
* **Boundary-parameter and deadbeat-rate witnesses**: formal witnesses documenting the $\alpha = 0$
  rate-interval boundary (`Papers.arxiv_2608_19010.not_hasAlphaExpDecayOn_zero`) and positive
  transient norm under
  deadbeat Lyapunov matrices $\|P_i\| = 1$ at $\alpha = 1$
  (`Papers.arxiv_2608_19010.exists_switching_norm_pos_at_deadbeat_formula`).

## Main declarations

* **Finite Loewner-normalized covering**:
  `Papers.arxiv_2608_19010.exists_finite_loewner_cover`.
* **Nonlinear switching dynamic feedback law**:
  `Papers.arxiv_2608_19010.switchingIndex`, `Papers.arxiv_2608_19010.switchingIndex_def`,
  `Papers.arxiv_2608_19010.switchingIndex_eq_of_le`,
  `Papers.arxiv_2608_19010.switchingIndex_eq_mod_of_lt`,
  `Papers.arxiv_2608_19010.switchingIndex_eq_zero_of_forall_ne`,
  `Papers.arxiv_2608_19010.switchingMode`, `Papers.arxiv_2608_19010.switchingMode_def`,
  `Papers.arxiv_2608_19010.switchingMode_eq_of_le`,
  `Papers.arxiv_2608_19010.switchingMode_eq_mod_add_one_of_lt`,
  `Papers.arxiv_2608_19010.switchingMode_eq_one_of_forall_ne`,
  `Papers.arxiv_2608_19010.switchingMode_mem_Icc`,
  `Papers.arxiv_2608_19010.switchingCtrlUpdate`,
  `Papers.arxiv_2608_19010.switchingCtrlUpdate_def`,
  `Papers.arxiv_2608_19010.switchingCtrlUpdate_apply`,
  `Papers.arxiv_2608_19010.switchingCtrlInput`,
  `Papers.arxiv_2608_19010.switchingCtrlInput_def`,
  `Papers.arxiv_2608_19010.switchingCtrlInput_apply`.
* **Closed-loop boundedness and uniform $\alpha$-exponential decay**:
  `Papers.arxiv_2608_19010.hasBoundedCtrlStateOn_and_hasAlphaExpDecayOn_switching`.
* **Characterization of robust dynamic stabilization**:
  `Papers.arxiv_2608_19010.EnablesRobustAlphaExpStabilization.subset_alphaStabilizableSet`,
  `Papers.arxiv_2608_19010.EnablesRobustStabilization.subset_stabilizableSet`,
  `Papers.arxiv_2608_19010.enablesRobustAlphaExpStabilization_iff_subset`,
  `Papers.arxiv_2608_19010.enablesRobustStabilization_tfae`,
  `Papers.arxiv_2608_19010.enablesRobustStabilization_iff_subset`,
  `Papers.arxiv_2608_19010.enablesRobustExpStabilization_iff_subset`.
* **Statement and proof-rate boundary witnesses**:
  `Papers.arxiv_2608_19010.not_hasAlphaExpDecayOn_zero`,
  `Papers.arxiv_2608_19010.exists_switching_norm_pos_at_deadbeat_formula`.

## Source correspondence

Corresponds to Section V and Appendix Subsection D of Amir Shakouri, Marieke Heidema, and
Henk J. van Waarde, *Robust Stabilization of Discrete-Time Linear Systems Requires Nonlinear
Dynamic Feedback* (`arXiv:2608.19010`):
* `main_results.tex` (Section V):
  * Finite Loewner-normalized covering (`lines 32–43`):
    `Papers.arxiv_2608_19010.exists_finite_loewner_cover`.
  * Switching mode map $\phi(x, z)$ and dynamic state-feedback law $(f, g)$ with $p = 2$
    (`lines 49–83`, eq. (9)):
    `Papers.arxiv_2608_19010.switchingIndex`, `Papers.arxiv_2608_19010.switchingMode`,
    `Papers.arxiv_2608_19010.switchingCtrlUpdate`,
    `Papers.arxiv_2608_19010.switchingCtrlInput`.
  * Closed-loop boundedness and uniform $\alpha$-exponential decay under the switching law
    (`lines 87–90`, proved in `appendix.tex:137–214`):
    `Papers.arxiv_2608_19010.hasBoundedCtrlStateOn_and_hasAlphaExpDecayOn_switching`.
  * Characterization of robust $\alpha$-exponential stabilization and equivalence of robust
    stabilization, robust exponential stabilization, and $\Sigma_{\mathrm{pk}} \subseteq
    \Sigma_{\mathrm{stab}}$ (`lines 10–18, 216–224`):
    `Papers.arxiv_2608_19010.EnablesRobustAlphaExpStabilization.subset_alphaStabilizableSet`,
    `Papers.arxiv_2608_19010.EnablesRobustStabilization.subset_stabilizableSet`,
    `Papers.arxiv_2608_19010.enablesRobustAlphaExpStabilization_iff_subset`,
    `Papers.arxiv_2608_19010.enablesRobustStabilization_tfae`,
    `Papers.arxiv_2608_19010.enablesRobustStabilization_iff_subset`,
    `Papers.arxiv_2608_19010.enablesRobustExpStabilization_iff_subset`.

## Formalization Notes

Two minor discrepancies in `arXiv:2608.19010` are resolved and witnessed here:
* **Half-open rate interval in `\label{th:dynamic_cont}` (`main_results.tex:89`)**: the statement
  writes $\alpha \in [0, 1)$, whereas the surrounding construction (`main_results.tex:49`),
  covering lemma (`main_results.tex:34`), main equivalence (`main_results.tex:12, 223`), and
  Appendix D proof (`appendix.tex:140, 198`) all use $\alpha \in (0, 1]$. For $\alpha = 0$, the
  required decay interval $[0, 0)$ is empty
  (`Papers.arxiv_2608_19010.not_hasAlphaExpDecayOn_zero`), whereas
  `\label{th:dynamic_cont}` holds for all $\alpha \in (0, 1]$
  (`Papers.arxiv_2608_19010.hasBoundedCtrlStateOn_and_hasAlphaExpDecayOn_switching`).
* **Deadbeat decay-rate formula in Appendix D (`appendix.tex:162, 195–199`)**: setting
  $\lambda_{\max} \coloneqq \max_i \lambda_{\max}(P_i)$ and $\eta = \sqrt{\alpha^2 -
  1 / \lambda_{\max}}$ allows $\eta = 0$ when $\alpha = 1$ and $P_i = I$ (admissible for
  deadbeat-stabilizable pairs such as $\{(0, 1), (2, 1)\}$); since falsification steps $t = T_j$
  contribute factors of $\kappa$ without $\eta$, $\|x(1)\|$ can be positive while $c \eta^1
  \|x(0)\| = 0$ (`Papers.arxiv_2608_19010.exists_switching_norm_pos_at_deadbeat_formula`).
  Choosing $M_P >
  1 / \alpha^2$ ensures $\eta = \sqrt{\alpha^2 - 1 / M_P} \in (0, \alpha)$ for all
  $\alpha \in (0, 1]$.
-/

@[expose] public section

namespace Papers.arxiv_2608_19010

open scoped Matrix MatrixOrder

/-! ### 1. Finite Loewner-Normalized Covering of Compact $\alpha$-Stabilizable Sets -/

section FiniteLoewnerCover

/-- Every compact subset $\Sigma_{\mathrm{pk}} \subseteq \Sigma_{\mathrm{stab}}(\alpha)$ with
$\alpha \in (0, 1]$ can be covered by finitely many Loewner-normalized Stein–Lyapunov inequalities:
there exist $q > 0$, symmetric matrices $P_i \ge I$, and feedback gains
$K_i \in \mathbb{R}^{m \times n}$ ($i \in \mathrm{Fin}\,q$) such that every
$(A, B) \in \Sigma_{\mathrm{pk}}$ satisfies
$\alpha^2 P_i - (A + B K_i)^\top P_i (A + B K_i) \ge I$ for some $i \in \mathrm{Fin}\,q$. -/
theorem exists_finite_loewner_cover {n m : ℕ} {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hcomp : IsCompact S_pk) (hsub : S_pk ⊆ alphaStabilizableSet n m α) :
    ∃ q : ℕ, 0 < q ∧
      ∃ (P : Fin q → Matrix (Fin n) (Fin n) ℝ) (K : Fin q → Matrix (Fin m) (Fin n) ℝ),
        (∀ i : Fin q, (1 : Matrix (Fin n) (Fin n) ℝ) ≤ P i) ∧
          ∀ ab ∈ S_pk, ∃ i : Fin q,
            (1 : Matrix (Fin n) (Fin n) ℝ) ≤
              (α ^ 2) • P i - (ab.1 + ab.2 * K i)ᵀ * P i * (ab.1 + ab.2 * K i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, Nat.zero_lt_one, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ le_rfl,
      fun _ _ ↦ ⟨0, (Subsingleton.elim _ _).le⟩⟩
  · rcases S_pk.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, Nat.zero_lt_one, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ le_rfl,
        fun _ hab ↦ False.elim hab⟩
    · obtain ⟨ab₀, hab₀, hmin⟩ :=
        ((lowerSemicontinuous_quadStabRadius hn hα.1).lowerSemicontinuousOn S_pk).exists_isMinOn
          hne hcomp
      have hr₀_pos : 0 < quadStabRadius α ab₀.1 ab₀.2 :=
        (quadStabRadius_pos_iff hn hα.1 ab₀.1 ab₀.2).mpr (hsub hab₀)
      let r : ℝ := quadStabRadius α ab₀.1 ab₀.2 / 2
      have hr_pos : 0 < r := half_pos hr₀_pos
      have hr_lt_of_mem : ∀ ab ∈ S_pk, r < quadStabRadius α ab.1 ab.2 := fun ab hab ↦ by
        have hle := isMinOn_iff.mp hmin ab hab
        dsimp [r]; linarith
      obtain ⟨s, hs_sub, hs_cov⟩ := exists_finset_cover_matrixPairBall hcomp hr_pos
      have hs_ne : s.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        obtain ⟨c, hc⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
        exact ⟨c, hc.1⟩
      let _ : Nonempty s := hs_ne.to_subtype
      let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
      choose P K hP hLyap using fun i : Fin (Fintype.card s) ↦
        (isAlphaQuadraticallyStabilizable_iff_exists_ge_one hα
          (isCompact_matrixPairBall r (e i).1.1 (e i).1.2)).mp
          (isAlphaQuadraticallyStabilizable_matrixPairBall_of_lt_quadStabRadius hr_pos.le
            (hr_lt_of_mem (e i).1 (hs_sub (e i).2)))
      refine ⟨Fintype.card s, Fintype.card_pos, P, K, hP, fun ab hab ↦ ?_⟩
      obtain ⟨c, hc_mem, hab_ball⟩ := Set.mem_iUnion₂.mp (hs_cov hab)
      refine ⟨e.symm ⟨c, hc_mem⟩, hLyap (e.symm ⟨c, hc_mem⟩) ab ?_⟩
      simpa [e.apply_symm_apply ⟨c, hc_mem⟩] using hab_ball

end FiniteLoewnerCover

/-! ### 2. Nonlinear Switching Dynamic State-Feedback Law ($p = 2$) -/

section SwitchingFeedbackLaw

private lemma fin_eq_of_nat_succ_cast_eq {q : ℕ} {i j : Fin q}
    (h : ((i.1 + 1 : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ)) : i = j :=
  Fin.ext (Nat.succ.inj (Nat.cast_inj.mp h))

/-- Zero-based mode index $\iota(x, z) \in \mathrm{Fin}\,q$ underlying the switching rule
$\phi(x, z) \in \{1, \dots, q\}$: if $z_2 = i + 1$ for $i \in \mathrm{Fin}\,q$ and
$x^\top P_i x \le z_1$, keep $i$; if $z_2 = i + 1$ and $z_1 < x^\top P_i x$, advance cyclically to
$(i + 1) \bmod q$; otherwise reset to index $0$ (corresponding to mode $1$). -/
noncomputable def switchingIndex {n q : ℕ} (hq : 0 < q)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin 2)) : Fin q :=
  let _ := Classical.propDecidable (∃ i : Fin q, z.ofLp 1 = ((i.1 + 1 : ℕ) : ℝ))
  if h : ∃ i : Fin q, z.ofLp 1 = ((i.1 + 1 : ℕ) : ℝ) then
    if x.ofLp ⬝ᵥ (P (Classical.choose h) *ᵥ x.ofLp) ≤ z.ofLp 0 then
      Classical.choose h
    else
      ⟨((Classical.choose h).1 + 1) % q, Nat.mod_lt _ hq⟩
  else
    ⟨0, hq⟩

/-- Definitional unfolding of `Papers.arxiv_2608_19010.switchingIndex`. -/
theorem switchingIndex_def {n q : ℕ} (hq : 0 < q)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin 2)) :
    let _ := Classical.propDecidable (∃ i : Fin q, z.ofLp 1 = ((i.1 + 1 : ℕ) : ℝ))
    switchingIndex hq P x z =
      if h : ∃ i : Fin q, z.ofLp 1 = ((i.1 + 1 : ℕ) : ℝ) then
        if x.ofLp ⬝ᵥ (P (Classical.choose h) *ᵥ x.ofLp) ≤ z.ofLp 0 then
          Classical.choose h
        else
          ⟨((Classical.choose h).1 + 1) % q, Nat.mod_lt _ hq⟩
      else
        ⟨0, hq⟩ :=
  rfl

/-- When $z_2 = i + 1$ for $i \in \mathrm{Fin}\,q$ and the quadratic test $x^\top P_i x \le z_1$
holds, `switchingIndex` retains the active index $i$. -/
theorem switchingIndex_eq_of_le {n q : ℕ} (hq : 0 < q) (P : Fin q → Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin 2)} {i : Fin q}
    (hz : z.ofLp 1 = ((i.1 + 1 : ℕ) : ℝ)) (hle : x.ofLp ⬝ᵥ (P i *ᵥ x.ofLp) ≤ z.ofLp 0) :
    switchingIndex hq P x z = i := by
  dsimp only [switchingIndex]
  split_ifs with hex hle'
  · exact fin_eq_of_nat_succ_cast_eq ((Classical.choose_spec hex).symm.trans hz)
  · have hc := fin_eq_of_nat_succ_cast_eq ((Classical.choose_spec hex).symm.trans hz)
    exact False.elim (hle' (hc.symm ▸ hle))
  · exact False.elim (hex ⟨i, hz⟩)

/-- When $z_2 = i + 1$ for $i \in \mathrm{Fin}\,q$ and the quadratic test is violated
($z_1 < x^\top P_i x$), `switchingIndex` advances cyclically to $(i + 1) \bmod q$. -/
theorem switchingIndex_eq_mod_of_lt {n q : ℕ} (hq : 0 < q) (P : Fin q → Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin 2)} {i : Fin q}
    (hz : z.ofLp 1 = ((i.1 + 1 : ℕ) : ℝ)) (hlt : z.ofLp 0 < x.ofLp ⬝ᵥ (P i *ᵥ x.ofLp)) :
    switchingIndex hq P x z = ⟨(i.1 + 1) % q, Nat.mod_lt _ hq⟩ := by
  dsimp only [switchingIndex]
  split_ifs with hex hle'
  · have hc := fin_eq_of_nat_succ_cast_eq ((Classical.choose_spec hex).symm.trans hz)
    exact False.elim ((not_le.mpr hlt) (hc ▸ hle'))
  · have hc := fin_eq_of_nat_succ_cast_eq ((Classical.choose_spec hex).symm.trans hz)
    exact Fin.ext (by dsimp only; rw [hc])
  · exact False.elim (hex ⟨i, hz⟩)

/-- When $z_2 \notin \{1, \dots, q\}$, `switchingIndex` resets to index $0 \in \mathrm{Fin}\,q$. -/
theorem switchingIndex_eq_zero_of_forall_ne {n q : ℕ} (hq : 0 < q)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin 2)}
    (hne : ∀ i : Fin q, z.ofLp 1 ≠ ((i.1 + 1 : ℕ) : ℝ)) :
    switchingIndex hq P x z = ⟨0, hq⟩ := by
  dsimp only [switchingIndex]
  split_ifs with hex
  · obtain ⟨i, hi⟩ := hex; exact False.elim (hne i hi)
  · exact False.elim (hex.elim fun i hi ↦ hne i hi)
  · rfl

/-- One-based switching mode function $\phi : \mathbb{R}^n \times \mathbb{R}^2 \to \{1, \dots, q\}$
taking values in $\mathbb{R}$ as `((switchingIndex hq P xz.1 xz.2).1 + 1 : ℕ)`. -/
noncomputable def switchingMode {n q : ℕ} (hq : 0 < q)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (((switchingIndex hq P xz.1 xz.2).1 + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2608_19010.switchingMode`. -/
theorem switchingMode_def {n q : ℕ} (hq : 0 < q)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) :
    switchingMode hq P xz = (((switchingIndex hq P xz.1 xz.2).1 + 1 : ℕ) : ℝ) :=
  rfl

/-- Stay branch of $\phi(x, z)$: if $z_2 = i + 1 \in \{1, \dots, q\}$ and $x^\top P_i x \le z_1$,
then $\phi(x, z) = z_2$. -/
theorem switchingMode_eq_of_le {n q : ℕ} (hq : 0 < q)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ)
    {xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)} {i : Fin q}
    (hz : xz.2.ofLp 1 = ((i.1 + 1 : ℕ) : ℝ))
    (hle : xz.1.ofLp ⬝ᵥ (P i *ᵥ xz.1.ofLp) ≤ xz.2.ofLp 0) :
    switchingMode hq P xz = xz.2.ofLp 1 := by
  rw [switchingMode_def, switchingIndex_eq_of_le hq P hz hle, hz]

/-- Cyclic increment branch of $\phi(x, z)$: if $z_2 = i + 1 \in \{1, \dots, q\}$ and
$z_1 < x^\top P_i x$, then $\phi(x, z) = ((i + 1) \bmod q) + 1$. -/
theorem switchingMode_eq_mod_add_one_of_lt {n q : ℕ} (hq : 0 < q)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ)
    {xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)} {i : Fin q}
    (hz : xz.2.ofLp 1 = ((i.1 + 1 : ℕ) : ℝ))
    (hlt : xz.2.ofLp 0 < xz.1.ofLp ⬝ᵥ (P i *ᵥ xz.1.ofLp)) :
    switchingMode hq P xz = ((((i.1 + 1) % q + 1 : ℕ)) : ℝ) := by
  rw [switchingMode_def, switchingIndex_eq_mod_of_lt hq P hz hlt]

/-- Fallback branch of $\phi(x, z)$: if $z_2 \notin \{1, \dots, q\}$, then $\phi(x, z) = 1$. -/
theorem switchingMode_eq_one_of_forall_ne {n q : ℕ} (hq : 0 < q)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ)
    {xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)}
    (hne : ∀ i : Fin q, xz.2.ofLp 1 ≠ ((i.1 + 1 : ℕ) : ℝ)) :
    switchingMode hq P xz = 1 := by
  rw [switchingMode_def, switchingIndex_eq_zero_of_forall_ne hq P hne]; simp

/-- The switching mode $\phi(x, z)$ always lies in the closed interval $[1, q]$. -/
theorem switchingMode_mem_Icc {n q : ℕ} (hq : 0 < q)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) :
    switchingMode hq P xz ∈ Set.Icc (1 : ℝ) (q : ℝ) := by
  rw [switchingMode_def]
  have hlt : (switchingIndex hq P xz.1 xz.2).1 < q := (switchingIndex hq P xz.1 xz.2).2
  exact ⟨by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _), by exact_mod_cast hlt⟩

/-- Controller state-update map $f : \mathbb{R}^n \times \mathbb{R}^2 \to \mathbb{R}^2$ of the
switching dynamic state-feedback law:
$f(x, z) = [\alpha^2 x^\top P_{\phi(x, z)} x - \|x\|^2,\; \phi(x, z)]^\top$. -/
noncomputable def switchingCtrlUpdate {n q : ℕ} (hq : 0 < q) (α : ℝ)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun xz ↦ WithLp.toLp 2
    ![α ^ 2 * (xz.1.ofLp ⬝ᵥ (P (switchingIndex hq P xz.1 xz.2) *ᵥ xz.1.ofLp)) - ‖xz.1‖ ^ 2,
      switchingMode hq P xz]

/-- Definitional unfolding of `Papers.arxiv_2608_19010.switchingCtrlUpdate`. -/
theorem switchingCtrlUpdate_def {n q : ℕ} (hq : 0 < q) (α : ℝ)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ) :
    switchingCtrlUpdate hq α P = fun xz ↦ WithLp.toLp 2
      ![α ^ 2 * (xz.1.ofLp ⬝ᵥ (P (switchingIndex hq P xz.1 xz.2) *ᵥ xz.1.ofLp)) - ‖xz.1‖ ^ 2,
        switchingMode hq P xz] :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2608_19010.switchingCtrlUpdate`. -/
@[simp, grind =]
theorem switchingCtrlUpdate_apply {n q : ℕ} (hq : 0 < q) (α : ℝ)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) :
    switchingCtrlUpdate hq α P xz = WithLp.toLp 2
      ![α ^ 2 * (xz.1.ofLp ⬝ᵥ (P (switchingIndex hq P xz.1 xz.2) *ᵥ xz.1.ofLp)) - ‖xz.1‖ ^ 2,
        switchingMode hq P xz] :=
  rfl

/-- Control-input map $g : \mathbb{R}^n \times \mathbb{R}^2 \to \mathbb{R}^m$ of the switching
dynamic state-feedback law: $g(x, z) = K_{\phi(x, z)} x$. -/
noncomputable def switchingCtrlInput {n m q : ℕ} (hq : 0 < q)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ) (K : Fin q → Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) :=
  fun xz ↦ WithLp.toLp 2 (K (switchingIndex hq P xz.1 xz.2) *ᵥ xz.1.ofLp)

/-- Definitional unfolding of `Papers.arxiv_2608_19010.switchingCtrlInput`. -/
theorem switchingCtrlInput_def {n m q : ℕ} (hq : 0 < q)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ) (K : Fin q → Matrix (Fin m) (Fin n) ℝ) :
    switchingCtrlInput hq P K =
      fun xz ↦ WithLp.toLp 2 (K (switchingIndex hq P xz.1 xz.2) *ᵥ xz.1.ofLp) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2608_19010.switchingCtrlInput`. -/
@[simp, grind =]
theorem switchingCtrlInput_apply {n m q : ℕ} (hq : 0 < q)
    (P : Fin q → Matrix (Fin n) (Fin n) ℝ) (K : Fin q → Matrix (Fin m) (Fin n) ℝ)
    (xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 2)) :
    switchingCtrlInput hq P K xz =
      WithLp.toLp 2 (K (switchingIndex hq P xz.1 xz.2) *ᵥ xz.1.ofLp) :=
  rfl

end SwitchingFeedbackLaw

/-! ### 3. Closed-Loop Boundedness and Uniform $\alpha$-Exponential Decay -/

section SwitchingClosedLoopAnalysis

open scoped Matrix.Norms.L2Operator

private lemma quad_bounds_of_ge_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : (1 : Matrix (Fin n) (Fin n) ℝ) ≤ P) {M_P : ℝ} (hM : ‖P‖ ≤ M_P)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (P *ᵥ v.ofLp) ∧ v.ofLp ⬝ᵥ (P *ᵥ v.ofLp) ≤ M_P * ‖v‖ ^ 2 := by
  have hnorm_sq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq v
  constructor
  · have hnn := (Matrix.le_iff.mp hP).dotProduct_mulVec_nonneg v.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hnn
    linarith
  · let pv : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (P *ᵥ v.ofLp)
    have hinn : v.ofLp ⬝ᵥ (P *ᵥ v.ofLp) = inner ℝ pv v := by
      simpa [pv] using (EuclideanSpace.inner_eq_star_dotProduct pv v).symm
    rw [hinn]
    calc
      inner ℝ pv v ≤ |inner ℝ pv v| := le_abs_self _
      _ ≤ ‖pv‖ * ‖v‖ := abs_real_inner_le_norm pv v
      _ ≤ (‖P‖ * ‖v‖) * ‖v‖ := by gcongr; exact Matrix.l2_opNorm_mulVec P v
      _ ≤ M_P * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]

private lemma lyapunov_step_le_of_ge_one {n m : ℕ} {α : ℝ}
    {A P : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ}
    (hLyap : (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      (α ^ 2) • P - (A + B * K)ᵀ * P * (A + B * K))
    (v : EuclideanSpace ℝ (Fin n)) :
    let y : Fin n → ℝ := (A + B * K) *ᵥ v.ofLp
    y ⬝ᵥ (P *ᵥ y) ≤ α ^ 2 * (v.ofLp ⬝ᵥ (P *ᵥ v.ofLp)) - ‖v‖ ^ 2 := by
  intro y
  have hnorm_sq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq v
  have hnn := (Matrix.le_iff.mp hLyap).dotProduct_mulVec_nonneg v.ofLp
  let M : Matrix (Fin n) (Fin n) ℝ := A + B * K
  have hconj : v.ofLp ⬝ᵥ ((Mᵀ * P * M) *ᵥ v.ofLp) = y ⬝ᵥ (P *ᵥ y) := by
    have hMv : M *ᵥ v.ofLp = y := rfl
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMv,
      Matrix.dotProduct_mulVec v.ofLp Mᵀ (P *ᵥ y), Matrix.vecMul_transpose, hMv]
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnn
  change 0 ≤ α ^ 2 * (v.ofLp ⬝ᵥ (P *ᵥ v.ofLp)) - v.ofLp ⬝ᵥ ((Mᵀ * P * M) *ᵥ v.ofLp) -
    v.ofLp ⬝ᵥ v.ofLp at hnn
  linarith

private lemma mod_dist_step {q : ℕ} (hq : 0 < q) (k i : Fin q) (hne : i ≠ k) :
    (k.1 + q - i.1) % q = (k.1 + q - (i.1 + 1) % q) % q + 1 := by
  have hi : i.1 < q := i.2
  have hk : k.1 < q := k.2
  have hval_ne : i.1 ≠ k.1 := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hmod1 : (i.1 + 1) % q = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : (k.1 + q - i.1) % q = k.1 - i.1 := by
      have heq : k.1 + q - i.1 = (k.1 - i.1) + q := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (k.1 + q - (i.1 + 1)) % q = k.1 - (i.1 + 1) := by
      have heq : k.1 + q - (i.1 + 1) = (k.1 - (i.1 + 1)) + q := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1, h1, h2]; omega
  · rcases eq_or_lt_of_le (by omega : i.1 + 1 ≤ q) with heq_q | hlt_q
    · have hmod1 : (i.1 + 1) % q = 0 := by rw [heq_q, Nat.mod_self]
      have h1 : (k.1 + q - i.1) % q = k.1 + 1 := by
        have heq : k.1 + q - i.1 = k.1 + 1 := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
      have h2 : (k.1 + q - 0) % q = k.1 := by
        rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      rw [hmod1, h1, h2]
    · rw [Nat.mod_eq_of_lt hlt_q, Nat.mod_eq_of_lt (by omega : k.1 + q - i.1 < q),
        Nat.mod_eq_of_lt (by omega : k.1 + q - (i.1 + 1) < q)]
      omega

private lemma exists_uniform_closedLoop_opNorm_bound {n m q : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hcomp : IsCompact S_pk) (K : Fin q → Matrix (Fin m) (Fin n) ℝ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ ab ∈ S_pk, ∀ i : Fin q, ‖ab.1 + ab.2 * K i‖ ≤ κ := by
  have hcont : Continuous
      (fun p : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) × Fin q ↦
        ‖p.1.1 + p.1.2 * K p.2‖) := continuous_norm.comp (by fun_prop)
  obtain ⟨C₀, hC₀⟩ := (hcomp.prod isCompact_univ).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 0 C₀, le_max_left 0 C₀, fun ab hab i ↦ ?_⟩
  have hle := hC₀ (ab, i) ⟨hab, trivial⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hle
  exact hle.trans (le_max_right 0 C₀)

private lemma norm_toLp_fin2_le_add_abs (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ |a| + |b| := by
  have hsq :
      ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ (|a| + |b|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs]
    nlinarith [abs_nonneg a, abs_nonneg b]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- For $\alpha \in (0, 1]$, any compact uncertainty set $\Sigma_{\mathrm{pk}}$, and any finite
Loewner-normalized family $(P_i, K_i)_{i \in \mathrm{Fin}\,q}$ ($q > 0$, $P_i \ge I$) covering
$\Sigma_{\mathrm{pk}}$, the switching dynamic state-feedback controller $(f, g)$ with $p = 2$
simultaneously guarantees bounded controller trajectories and uniform $\alpha$-exponential plant
state decay across $\Sigma_{\mathrm{pk}}$. -/
theorem hasBoundedCtrlStateOn_and_hasAlphaExpDecayOn_switching {n m q : ℕ} (hq : 0 < q)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hcomp : IsCompact S_pk)
    {P : Fin q → Matrix (Fin n) (Fin n) ℝ} {K : Fin q → Matrix (Fin m) (Fin n) ℝ}
    (hP : ∀ i : Fin q, (1 : Matrix (Fin n) (Fin n) ℝ) ≤ P i)
    (hcov : ∀ ab ∈ S_pk, ∃ i : Fin q,
      (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        (α ^ 2) • P i - (ab.1 + ab.2 * K i)ᵀ * P i * (ab.1 + ab.2 * K i)) :
    HasBoundedCtrlStateOn S_pk (switchingCtrlUpdate hq α P) (switchingCtrlInput hq P K) ∧
      HasAlphaExpDecayOn α S_pk (switchingCtrlUpdate hq α P) (switchingCtrlInput hq P K) := by
  let f := switchingCtrlUpdate hq α P
  let g := switchingCtrlInput hq P K
  rcases S_pk.eq_empty_or_nonempty with rfl | hne
  · exact ⟨hasBoundedCtrlStateOn_empty f g,
      hasAlphaExpDecayOn_iff.mpr ⟨1, le_rfl, 0, ⟨le_rfl, hα.1⟩, fun _ hab ↦ False.elim hab⟩⟩
  · have hα_pos : 0 < α := hα.1
    have hα_sq_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
    have hα_sq_le_one : α ^ 2 ≤ 1 := by nlinarith [hα.2]
    let hu_ne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
    let M_P : ℝ := max (1 / α ^ 2 + 1) (Finset.univ.sup' hu_ne fun i ↦ ‖P i‖)
    have hM_ge_inv : 1 / α ^ 2 + 1 ≤ M_P := le_max_left _ _
    have hinv_ge_one : 1 ≤ 1 / α ^ 2 := (one_le_div hα_sq_pos).mpr hα_sq_le_one
    have hM_ge_one : 1 ≤ M_P := by linarith
    have hM_pos : 0 < M_P := by linarith
    have hquad : ∀ (i : Fin q) (v : EuclideanSpace ℝ (Fin n)),
        ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (P i *ᵥ v.ofLp) ∧ v.ofLp ⬝ᵥ (P i *ᵥ v.ofLp) ≤ M_P * ‖v‖ ^ 2 :=
      fun i v ↦ quad_bounds_of_ge_one (hP i)
        ((Finset.le_sup' (fun j ↦ ‖P j‖) (Finset.mem_univ i)).trans (le_max_right _ _)) v
    have hdiff_pos : 0 < α ^ 2 - 1 / M_P := by
      have hmul := mul_lt_mul_of_pos_right (by linarith : 1 / α ^ 2 < M_P) hα_sq_pos
      rw [div_mul_cancel₀ 1 hα_sq_pos.ne'] at hmul
      have hdiv_lt : 1 / M_P < α ^ 2 := (div_lt_iff₀ hM_pos).mpr (by linarith)
      linarith
    have hdiff_lt : α ^ 2 - 1 / M_P < α ^ 2 := by linarith [div_pos zero_lt_one hM_pos]
    let η : ℝ := √(α ^ 2 - 1 / M_P)
    have hη_pos : 0 < η := Real.sqrt_pos.mpr hdiff_pos
    have hη_sq : η ^ 2 = α ^ 2 - 1 / M_P := Real.sq_sqrt hdiff_pos.le
    have hη_lt_α : η < α :=
      (Real.sqrt_lt_sqrt hdiff_pos.le hdiff_lt).trans_eq (Real.sqrt_sq hα_pos.le)
    obtain ⟨κ, hκ_nonneg, hκ⟩ := exists_uniform_closedLoop_opNorm_bound hcomp K
    let R : ℝ := max 1 (√M_P * κ / η)
    have hR_ge_one : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := by linarith
    have hκ_le_Rη : √M_P * κ ≤ R * η := (div_le_iff₀ hη_pos).mp (le_max_right _ _)
    let c : ℝ := R ^ (q - 1) * √M_P
    have hc_ge_one : 1 ≤ c := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR_ge_one)
      (Real.sqrt_one ▸ Real.sqrt_le_sqrt hM_ge_one)
    have hdecay_all : ∀ ab ∈ S_pk, ∀ (x₀ : EuclideanSpace ℝ (Fin n))
        (z₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ),
        ‖closedLoopState ab.1 ab.2 f g t x₀ z₀‖ ≤ c * η ^ t * ‖x₀‖ := by
      intro ⟨A, B⟩ hab x₀ z₀
      obtain ⟨k_star, hk_star⟩ := hcov (A, B) hab
      let x : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦ closedLoopState A B f g t x₀ z₀
      let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ closedLoopCtrlState A B f g t x₀ z₀
      let ι : ℕ → Fin q := fun t ↦ switchingIndex hq P (x t) (z t)
      let d : Fin q → ℕ := fun i ↦ (k_star.1 + q - i.1) % q
      let V : ℕ → ℝ := fun t ↦ √((x t).ofLp ⬝ᵥ (P (ι t) *ᵥ (x t).ofLp))
      have hV_nonneg : ∀ t : ℕ, 0 ≤ V t := fun _ ↦ Real.sqrt_nonneg _
      have hV_sq : ∀ t : ℕ, V t ^ 2 = (x t).ofLp ⬝ᵥ (P (ι t) *ᵥ (x t).ofLp) := fun t ↦
        Real.sq_sqrt ((sq_nonneg ‖x t‖).trans (hquad (ι t) (x t)).1)
      have hnorm_le_V : ∀ t : ℕ, ‖x t‖ ≤ V t := fun t ↦
        Real.sqrt_sq (norm_nonneg (x t)) ▸ Real.sqrt_le_sqrt (hquad (ι t) (x t)).1
      have hV_le_norm : ∀ t : ℕ, V t ≤ √M_P * ‖x t‖ := fun t ↦
        (Real.sqrt_le_sqrt (hquad (ι t) (x t)).2).trans_eq
          (by rw [Real.sqrt_mul hM_pos.le, Real.sqrt_sq (norm_nonneg (x t))])
      have hx_step : ∀ t : ℕ, (x (t + 1)).ofLp = (A + B * K (ι t)) *ᵥ (x t).ofLp := fun t ↦ by
        change (closedLoopState A B f g (t + 1) x₀ z₀).ofLp = _
        rw [closedLoopState_succ]
        simp only [g, switchingCtrlInput_apply, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]; rfl
      have hx_norm_step : ∀ t : ℕ, ‖x (t + 1)‖ ≤ κ * ‖x t‖ := fun t ↦ by
        have heq : x (t + 1) =
            (EuclideanSpace.equiv (Fin n) ℝ).symm ((A + B * K (ι t)) *ᵥ (x t).ofLp) := by
          ext j; exact congrFun (hx_step t) j
        rw [heq]
        exact (Matrix.l2_opNorm_mulVec (A + B * K (ι t)) (x t)).trans
          (mul_le_mul_of_nonneg_right (hκ (A, B) hab (ι t)) (norm_nonneg (x t)))
      have hz_zero : ∀ t : ℕ, (z (t + 1)).ofLp 0 = α ^ 2 * V t ^ 2 - ‖x t‖ ^ 2 := fun t ↦ by
        change (closedLoopCtrlState A B f g (t + 1) x₀ z₀).ofLp 0 = _
        rw [closedLoopCtrlState_succ, hV_sq t]; simp [f, ι, x, z]
      have hz_one : ∀ t : ℕ, (z (t + 1)).ofLp 1 = (((ι t).1 + 1 : ℕ) : ℝ) := fun t ↦ by
        change (closedLoopCtrlState A B f g (t + 1) x₀ z₀).ofLp 1 = _
        rw [closedLoopCtrlState_succ]; simp [f, switchingMode_def, ι, x, z]
      have hpot_step : ∀ t : ℕ,
          R ^ d (ι (t + 1)) * V (t + 1) ≤ η * (R ^ d (ι t) * V t) := fun t ↦ by
        rcases le_or_gt ((x (t + 1)).ofLp ⬝ᵥ (P (ι t) *ᵥ (x (t + 1)).ofLp))
            ((z (t + 1)).ofLp 0) with hle | hgt
        · have hι_eq : ι (t + 1) = ι t := switchingIndex_eq_of_le hq P (hz_one t) hle
          have hnorm_lb : (1 / M_P) * V t ^ 2 ≤ ‖x t‖ ^ 2 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM_pos, mul_comm, hV_sq t]
            exact (hquad (ι t) (x t)).2
          have hV_next_sq : V (t + 1) ^ 2 ≤ (η * V t) ^ 2 := by
            have h1 : V (t + 1) ^ 2 ≤ α ^ 2 * V t ^ 2 - ‖x t‖ ^ 2 := by
              rw [hV_sq (t + 1), hι_eq, ← hz_zero t]; exact hle
            calc
              V (t + 1) ^ 2 ≤ α ^ 2 * V t ^ 2 - (1 / M_P) * V t ^ 2 := by linarith
              _ = (η * V t) ^ 2 := by rw [mul_pow, hη_sq]; ring
          have hV_next : V (t + 1) ≤ η * V t :=
            (sq_le_sq₀ (hV_nonneg (t + 1)) (mul_nonneg hη_pos.le (hV_nonneg t))).mp hV_next_sq
          rw [hι_eq]; nlinarith [pow_nonneg hR_pos.le (d (ι t))]
        · have hne_k : ι t ≠ k_star := fun heq_k ↦ by
            have hstep_k := lyapunov_step_le_of_ge_one hk_star (x t)
            dsimp only at hstep_k
            rw [← heq_k, ← hx_step t, ← hV_sq t, ← hz_zero t] at hstep_k
            linarith
          have hι_mod : ι (t + 1) = ⟨((ι t).1 + 1) % q, Nat.mod_lt _ hq⟩ :=
            switchingIndex_eq_mod_of_lt hq P (hz_one t) hgt
          have hd_eq : d (ι t) = d (ι (t + 1)) + 1 := by
            dsimp [d]; rw [hι_mod]; exact mod_dist_step hq k_star (ι t) hne_k
          have hV_jump : V (t + 1) ≤ R * η * V t := by
            calc
              V (t + 1) ≤ √M_P * (κ * ‖x t‖) := (hV_le_norm (t + 1)).trans
                (mul_le_mul_of_nonneg_left (hx_norm_step t) (Real.sqrt_nonneg _))
              _ = (√M_P * κ) * ‖x t‖ := (mul_assoc _ _ _).symm
              _ ≤ (√M_P * κ) * V t := mul_le_mul_of_nonneg_left (hnorm_le_V t) (by positivity)
              _ ≤ (R * η) * V t := mul_le_mul_of_nonneg_right hκ_le_Rη (hV_nonneg t)
          calc
            R ^ d (ι (t + 1)) * V (t + 1)
              ≤ R ^ d (ι (t + 1)) * (R * η * V t) :=
                mul_le_mul_of_nonneg_left hV_jump (pow_nonneg hR_pos.le _)
            _ = η * (R ^ d (ι t) * V t) := by rw [hd_eq, pow_succ]; ring
      have hpot_ind : ∀ t : ℕ, R ^ d (ι t) * V t ≤ η ^ t * (R ^ d (ι 0) * V 0) := fun t ↦ by
        induction t with
        | zero => simp
        | succ t ih =>
          calc
            R ^ d (ι (t + 1)) * V (t + 1) ≤ η * (R ^ d (ι t) * V t) := hpot_step t
            _ ≤ η * (η ^ t * (R ^ d (ι 0) * V 0)) := mul_le_mul_of_nonneg_left ih hη_pos.le
            _ = η ^ (t + 1) * (R ^ d (ι 0) * V 0) := by rw [pow_succ']; ring
      intro t
      have hR_d0 : R ^ d (ι 0) ≤ R ^ (q - 1) :=
        pow_le_pow_right₀ hR_ge_one (Nat.le_sub_one_of_lt (Nat.mod_lt _ hq))
      have hV0_le : V 0 ≤ √M_P * ‖x₀‖ := by simpa [x] using hV_le_norm 0
      calc
        ‖x t‖ ≤ 1 * V t := by linarith [hnorm_le_V t]
        _ ≤ R ^ d (ι t) * V t := mul_le_mul_of_nonneg_right (one_le_pow₀ hR_ge_one) (hV_nonneg t)
        _ ≤ η ^ t * (R ^ d (ι 0) * V 0) := hpot_ind t
        _ ≤ η ^ t * (R ^ (q - 1) * (√M_P * ‖x₀‖)) := by gcongr
        _ = c * η ^ t * ‖x₀‖ := by dsimp [c]; ring
    refine ⟨hasBoundedCtrlStateOn_iff_exists_norm_le.mpr fun x₀ z₀ ⟨A, B⟩ hab ↦ ?_,
      hasAlphaExpDecayOn_iff.mpr ⟨c, hc_ge_one, η, ⟨hη_pos.le, hη_lt_α⟩, hdecay_all⟩⟩
    refine ⟨max ‖z₀‖ (M_P * (c * ‖x₀‖) ^ 2 + (q : ℝ)), fun t ↦ ?_⟩
    cases t with
    | zero => rw [closedLoopCtrlState_zero]; exact le_max_left _ _
    | succ t =>
      rw [closedLoopCtrlState_succ]
      let xt := closedLoopState A B f g t x₀ z₀
      let zt := closedLoopCtrlState A B f g t x₀ z₀
      let it := switchingIndex hq P xt zt
      have hxt_le : ‖xt‖ ≤ c * ‖x₀‖ := (hdecay_all (A, B) hab x₀ z₀ t).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by linarith) (pow_le_one₀ hη_pos.le (hη_lt_α.le.trans hα.2)))
          (norm_nonneg x₀))
      have hquad_xt := hquad it xt
      let z₁ : ℝ := α ^ 2 * (xt.ofLp ⬝ᵥ (P it *ᵥ xt.ofLp)) - ‖xt‖ ^ 2
      let z₂ : ℝ := switchingMode hq P (xt, zt)
      have hz₁_abs : |z₁| ≤ M_P * (c * ‖x₀‖) ^ 2 := by
        have hnn : 0 ≤ xt.ofLp ⬝ᵥ (P it *ᵥ xt.ofLp) := (sq_nonneg ‖xt‖).trans hquad_xt.1
        have hz₁_lo : -(M_P * ‖xt‖ ^ 2) ≤ z₁ := by
          dsimp [z₁]; nlinarith [le_mul_of_one_le_left (sq_nonneg ‖xt‖) hM_ge_one]
        have hz₁_hi : z₁ ≤ M_P * ‖xt‖ ^ 2 := by
          dsimp [z₁]; nlinarith [hquad_xt.2, sq_nonneg ‖xt‖]
        exact (abs_le.mpr ⟨hz₁_lo, hz₁_hi⟩).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg xt) hxt_le 2) hM_pos.le)
      have hz₂_abs : |z₂| ≤ (q : ℝ) := by
        have hmem := switchingMode_mem_Icc hq P (xt, zt)
        rw [abs_of_nonneg (by linarith [hmem.1])]; exact hmem.2
      have hnorm_f : ‖f (xt, zt)‖ ≤ |z₁| + |z₂| := by
        simpa [f, z₁, z₂, xt, zt, it] using norm_toLp_fin2_le_add_abs z₁ z₂
      exact (hnorm_f.trans (add_le_add hz₁_abs hz₂_abs)).trans (le_max_right _ _)

end SwitchingClosedLoopAnalysis

/-! ### 4. Necessary and Sufficient Conditions for Robust Dynamic Stabilization -/

section RobustStabilizationCharacterization

private lemma map_real_mulVec_complex {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ) (w : Fin s → ℝ) :
    (fun i ↦ ((M *ᵥ w) i : ℂ)) = (M.map (algebraMap ℝ ℂ)) *ᵥ (fun j ↦ (w j : ℂ)) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma exists_traj_norm_lower_bound_of_notMem_alphaStabilizableSet {n m p : ℕ}
    {α : ℝ} (hα : 0 < α) {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hnot : (A, B) ∉ alphaStabilizableSet n m α)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin n)) (δ : ℝ),
      ‖x₀‖ = 1 ∧ 0 < δ ∧
        ∀ (z₀ : EuclideanSpace ℝ (Fin p)) (t : ℕ),
          δ * α ^ t ≤ ‖closedLoopState A B f g t x₀ z₀‖ := by
  rw [mem_alphaStabilizableSet_iff, Matrix.isDiskStabilizable_iff_pbh hα] at hnot
  push Not at hnot
  obtain ⟨μ, v, hμ, hv_ne, hAv, hBv⟩ := hnot
  dsimp only at hAv hBv
  obtain ⟨j, hvj⟩ := Function.ne_iff.mp hv_ne
  let x₀ : EuclideanSpace ℝ (Fin n) := PiLp.single 2 j 1
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀, PiLp.norm_single]
  let φ : (Fin n → ℝ) → ℂ := fun w ↦ v ⬝ᵥ (fun i ↦ (w i : ℂ))
  have hφ_x₀ : φ x₀.ofLp = v j := by
    simp [φ, x₀, dotProduct, Pi.single_apply, apply_ite]
  have hφ_step : ∀ (w : Fin n → ℝ) (u : Fin m → ℝ), φ (A *ᵥ w + B *ᵥ u) = μ * φ w := by
    intro w u
    let wℂ : Fin n → ℂ := fun i ↦ (w i : ℂ)
    let uℂ : Fin m → ℂ := fun k ↦ (u k : ℂ)
    have hcast : (fun i ↦ (((A *ᵥ w) i + (B *ᵥ u) i : ℝ) : ℂ)) =
        (A.map (algebraMap ℝ ℂ)) *ᵥ wℂ + (B.map (algebraMap ℝ ℂ)) *ᵥ uℂ := by
      ext i
      simp only [Pi.add_apply, Complex.ofReal_add]
      exact congrArg₂ (· + ·) (congrFun (map_real_mulVec_complex A w) i)
        (congrFun (map_real_mulVec_complex B u) i)
    have hA_term : v ⬝ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ wℂ) = μ * (v ⬝ᵥ wℂ) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.transpose_map, hAv,
        smul_dotProduct, smul_eq_mul]
    have hB_term : v ⬝ᵥ ((B.map (algebraMap ℝ ℂ)) *ᵥ uℂ) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.transpose_map, hBv,
        zero_dotProduct]
    dsimp [φ]
    rw [hcast, dotProduct_add, hA_term, hB_term, add_zero]
  have hφ_traj : ∀ (z₀ : EuclideanSpace ℝ (Fin p)) (t : ℕ),
      φ (closedLoopState A B f g t x₀ z₀).ofLp = μ ^ t * v j := fun z₀ t ↦ by
    induction t with
    | zero => rw [closedLoopState_zero, hφ_x₀, pow_zero, one_mul]
    | succ t ih => rw [closedLoopState_succ, hφ_step, ih, pow_succ', mul_assoc]
  let S_v : ℝ := ∑ i : Fin n, ‖v i‖
  have hvj_pos : 0 < ‖v j‖ := norm_pos_iff.mpr hvj
  have hSv_pos : 0 < S_v :=
    hvj_pos.trans_le (Finset.single_le_sum (fun i _ ↦ norm_nonneg (v i)) (Finset.mem_univ j))
  have hφ_le : ∀ x : EuclideanSpace ℝ (Fin n), ‖φ x.ofLp‖ ≤ S_v * ‖x‖ := fun x ↦ by
    dsimp [φ, S_v]
    calc
      ‖v ⬝ᵥ (fun i ↦ (x.ofLp i : ℂ))‖
        ≤ ∑ i : Fin n, ‖v i * (x.ofLp i : ℂ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ‖v i‖ * ‖x.ofLp i‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, Complex.norm_real]
      _ ≤ ∑ i : Fin n, ‖v i‖ * ‖x‖ := by gcongr with i; exact PiLp.norm_apply_le x i
      _ = (∑ i : Fin n, ‖v i‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
  refine ⟨x₀, ‖v j‖ / S_v, hx₀_norm, div_pos hvj_pos hSv_pos, fun z₀ t ↦ ?_⟩
  have hlb : ‖v j‖ * α ^ t ≤ S_v * ‖closedLoopState A B f g t x₀ z₀‖ := by
    calc
      ‖v j‖ * α ^ t ≤ ‖v j‖ * ‖μ‖ ^ t := by gcongr
      _ = ‖μ ^ t * v j‖ := by rw [norm_mul, norm_pow, mul_comm]
      _ = ‖φ (closedLoopState A B f g t x₀ z₀).ofLp‖ := by rw [← hφ_traj z₀ t]
      _ ≤ S_v * ‖closedLoopState A B f g t x₀ z₀‖ := hφ_le _
  rw [div_mul_eq_mul_div, div_le_iff₀ hSv_pos, mul_comm _ S_v]
  exact hlb

/-- Necessity of pointwise $\alpha$-stabilizability: for $\alpha > 0$, any uncertainty set
$\Sigma_{\mathrm{pk}}$ enabling robust $\alpha$-exponential stabilization is contained in
$\Sigma_{\mathrm{stab}}(\alpha)$ (without requiring $\Sigma_{\mathrm{pk}}$ to be compact). -/
theorem EnablesRobustAlphaExpStabilization.subset_alphaStabilizableSet {n m : ℕ} {α : ℝ}
    (hα : 0 < α) {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (h : EnablesRobustAlphaExpStabilization α S_pk) :
    S_pk ⊆ alphaStabilizableSet n m α := by
  obtain ⟨p, _, f, g, _, hexp⟩ := enablesRobustAlphaExpStabilization_iff.mp h
  obtain ⟨c, _, η, ⟨hη₀, hηα⟩, hbound⟩ := hasAlphaExpDecayOn_iff.mp hexp
  intro ⟨A, B⟩ hab
  by_contra hnot
  obtain ⟨x₀, δ, hx₀_norm, hδ_pos, hlb⟩ :=
    exists_traj_norm_lower_bound_of_notMem_alphaStabilizableSet hα hnot f g
  have hineq : ∀ t : ℕ, δ ≤ c * (η / α) ^ t := fun t ↦ by
    have hαt_pos : 0 < α ^ t := pow_pos hα t
    have hub := hbound (A, B) hab x₀ 0 t
    rw [hx₀_norm, mul_one] at hub
    calc
      δ = (δ * α ^ t) / α ^ t := (mul_div_cancel_right₀ δ hαt_pos.ne').symm
      _ ≤ (c * η ^ t) / α ^ t := div_le_div_of_nonneg_right ((hlb 0 t).trans hub) hαt_pos.le
      _ = c * (η / α) ^ t := by rw [div_pow, mul_div_assoc]
  have htend : Filter.Tendsto (fun t : ℕ ↦ c * (η / α) ^ t) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hη₀ hα.le) ((div_lt_one hα).mpr hηα))
  linarith [ge_of_tendsto htend (Filter.Eventually.of_forall hineq)]

/-- Necessity of pointwise Schur stabilizability: any uncertainty set $\Sigma_{\mathrm{pk}}$
enabling robust stabilization is contained in $\Sigma_{\mathrm{stab}}$ (without requiring
$\Sigma_{\mathrm{pk}}$ to be compact). -/
theorem EnablesRobustStabilization.subset_stabilizableSet {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (h : EnablesRobustStabilization S_pk) :
    S_pk ⊆ stabilizableSet n m := by
  obtain ⟨p, _, f, g, hgas, _⟩ := enablesRobustStabilization_iff.mp h
  rw [hasClosedLoopGASOn_iff] at hgas
  rw [stabilizableSet_def]
  intro ⟨A, B⟩ hab
  by_contra hnot
  obtain ⟨x₀, δ, _, hδ_pos, hlb⟩ :=
    exists_traj_norm_lower_bound_of_notMem_alphaStabilizableSet zero_lt_one hnot f g
  have hnorm_tend :
      Filter.Tendsto (fun t : ℕ ↦ ‖closedLoopState A B f g t x₀ 0‖) Filter.atTop (nhds 0) := by
    simpa [← closedLoopState_def] using ((hgas (A, B) hab).tendsto_zero x₀ 0).norm
  have hge_δ : ∀ t : ℕ, δ ≤ ‖closedLoopState A B f g t x₀ 0‖ := fun t ↦ by simpa using hlb 0 t
  linarith [ge_of_tendsto hnorm_tend (Filter.Eventually.of_forall hge_δ)]

/-- For $\alpha \in (0, 1]$ and any compact uncertainty set $\Sigma_{\mathrm{pk}}$,
$\Sigma_{\mathrm{pk}}$ enables robust $\alpha$-exponential stabilization by nonlinear dynamic
state feedback if and only if $\Sigma_{\mathrm{pk}} \subseteq \Sigma_{\mathrm{stab}}(\alpha)$. -/
theorem enablesRobustAlphaExpStabilization_iff_subset {n m : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1)
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hcomp : IsCompact S_pk) :
    EnablesRobustAlphaExpStabilization α S_pk ↔ S_pk ⊆ alphaStabilizableSet n m α := by
  refine ⟨fun h ↦ h.subset_alphaStabilizableSet hα.1, fun hsub ↦ ?_⟩
  obtain ⟨q, hq, P, K, hP, hcov⟩ := exists_finite_loewner_cover hα hcomp hsub
  exact enablesRobustAlphaExpStabilization_iff.mpr
    ⟨2, Nat.zero_lt_two, switchingCtrlUpdate hq α P, switchingCtrlInput hq P K,
      hasBoundedCtrlStateOn_and_hasAlphaExpDecayOn_switching hq hα hcomp hP hcov⟩

/-- For any compact uncertainty set $\Sigma_{\mathrm{pk}}$, the following are equivalent:
1. $\Sigma_{\mathrm{pk}}$ enables robust stabilization;
2. $\Sigma_{\mathrm{pk}}$ enables robust exponential stabilization;
3. $\Sigma_{\mathrm{pk}} \subseteq \Sigma_{\mathrm{stab}}$. -/
theorem enablesRobustStabilization_tfae {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hcomp : IsCompact S_pk) :
    List.TFAE [
      EnablesRobustStabilization S_pk,
      EnablesRobustExpStabilization S_pk,
      S_pk ⊆ stabilizableSet n m] := by
  tfae_have 2 → 1 := EnablesRobustExpStabilization.enablesRobustStabilization
  tfae_have 1 → 3 := EnablesRobustStabilization.subset_stabilizableSet
  tfae_have 3 → 2 := fun hsub ↦ by
    rw [enablesRobustExpStabilization_iff]
    rw [stabilizableSet_def] at hsub
    exact (enablesRobustAlphaExpStabilization_iff_subset ⟨zero_lt_one, le_rfl⟩ hcomp).mpr hsub
  tfae_finish

/-- For any compact uncertainty set $\Sigma_{\mathrm{pk}}$, $\Sigma_{\mathrm{pk}}$ enables robust
stabilization if and only if $\Sigma_{\mathrm{pk}} \subseteq \Sigma_{\mathrm{stab}}$. -/
theorem enablesRobustStabilization_iff_subset {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hcomp : IsCompact S_pk) :
    EnablesRobustStabilization S_pk ↔ S_pk ⊆ stabilizableSet n m :=
  (enablesRobustStabilization_tfae hcomp).out 1 3

/-- For any compact uncertainty set $\Sigma_{\mathrm{pk}}$, $\Sigma_{\mathrm{pk}}$ enables robust
exponential stabilization if and only if $\Sigma_{\mathrm{pk}} \subseteq
\Sigma_{\mathrm{stab}}$. -/
theorem enablesRobustExpStabilization_iff_subset {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hcomp : IsCompact S_pk) :
    EnablesRobustExpStabilization S_pk ↔ S_pk ⊆ stabilizableSet n m :=
  (enablesRobustStabilization_tfae hcomp).out 2 3

end RobustStabilizationCharacterization

/-! ### 5. Boundary-Parameter and Deadbeat Decay-Rate Witnesses -/

section DiscrepancyWitnesses

open scoped Matrix.Norms.L2Operator

/-- At rate parameter $\alpha = 0$, uniform $\alpha$-exponential plant decay never holds for any
uncertainty set $\Sigma_{\mathrm{pk}}$ and feedback maps $(f, g)$, because the required rate
interval $[0, 0)$ is empty. -/
theorem not_hasAlphaExpDecayOn_zero {n m p : ℕ}
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ))
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)) :
    ¬ HasAlphaExpDecayOn 0 S_pk f g :=
  fun h ↦ lt_irrefl 0 h.alpha_pos

/-- Explicit scalar two-mode witness ($n = 1$, $m = 1$, $q = 2$, $\alpha = 1$) on
$\Sigma_{\mathrm{pk}} = \{(0, I_1), (2 I_1, I_1)\}$ with $P_0 = P_1 = I_1$ and
$K_0 = 0$, $K_1 = -2 I_1$: all Loewner-normalized covering hypotheses hold with $\|P_i\| = 1$
(so $\sqrt{\alpha^2 - 1 / \|P_i\|} = 0$), yet starting from $x_0 = [1]$ ($\|x_0\| = 1$) and
$z_0 = [10, 1]^\top$ on $(2 I_1, I_1) \in \Sigma_{\mathrm{pk}}$, the switching closed-loop plant
state at $t = 1$ has $\|x(1)\| = 2 > 0$, refuting the unshifted bound
$\|x(1)\| \le c (\sqrt{1^2 - 1 / \|P_0\|})^1 \|x_0\|$ for every $c \in \mathbb{R}$. -/
theorem exists_switching_norm_pos_at_deadbeat_formula :
    let ab₀ : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ := (0, 1)
    let ab₁ : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ := ((2 : ℝ) • 1, 1)
    let S_pk : Set (Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ) := {ab₀, ab₁}
    let P : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let K : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![0, (-2 : ℝ) • 1]
    let f := switchingCtrlUpdate Nat.zero_lt_two 1 P
    let g := switchingCtrlInput Nat.zero_lt_two P K
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 1]
    IsCompact S_pk ∧
      S_pk ⊆ stabilizableSet 1 1 ∧
      (∀ i : Fin 2, (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ P i) ∧
      (∀ i : Fin 2, ‖P i‖ = 1) ∧
      (∀ ab ∈ S_pk, ∃ i : Fin 2,
        (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
          ((1 : ℝ) ^ 2) • P i - (ab.1 + ab.2 * K i)ᵀ * P i * (ab.1 + ab.2 * K i)) ∧
      ab₁ ∈ S_pk ∧
      ‖x₀‖ = 1 ∧
      ‖closedLoopState ab₁.1 ab₁.2 f g 1 x₀ z₀‖ = 2 ∧
      ∀ c : ℝ,
        ¬ ‖closedLoopState ab₁.1 ab₁.2 f g 1 x₀ z₀‖ ≤
          c * (√((1 : ℝ) ^ 2 - 1 / ‖P 0‖)) ^ 1 * ‖x₀‖ := by
  intro ab₀ ab₁ S_pk P K f g x₀ z₀
  have hcomp : IsCompact S_pk := isCompact_singleton.insert ab₀
  have hP : ∀ i : Fin 2, (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ P i := fun _ ↦ le_rfl
  have hnorm_one : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 :=
    le_antisymm Matrix.l2_opNorm_one_le (by simp)
  have hP_norm : ∀ i : Fin 2, ‖P i‖ = 1 := fun _ ↦ hnorm_one
  have hcov : ∀ ab ∈ S_pk, ∃ i : Fin 2,
      (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
        ((1 : ℝ) ^ 2) • P i - (ab.1 + ab.2 * K i)ᵀ * P i * (ab.1 + ab.2 * K i) := by
    rintro ab (rfl | rfl)
    · refine ⟨0, ?_⟩
      suffices ((1 : ℝ) ^ 2) • P 0 - (ab₀.1 + ab₀.2 * K 0)ᵀ * P 0 * (ab₀.1 + ab₀.2 * K 0) = 1 by
        rw [this]
      ext i j; fin_cases i; fin_cases j; simp [P, K, ab₀]
    · refine ⟨1, ?_⟩
      have hcl : ab₁.1 + ab₁.2 * K 1 = 0 := by ext i j; fin_cases i; fin_cases j; simp [K, ab₁]
      rw [hcl]; simp [P]
  have hsub : S_pk ⊆ stabilizableSet 1 1 := by
    rw [stabilizableSet_def]; intro ab hab
    obtain ⟨i, hi⟩ := hcov ab hab
    exact (isAlphaQuadraticallyStabilizable_singleton_iff zero_lt_one).mp
      ((isAlphaQuadraticallyStabilizable_iff_exists_ge_one ⟨zero_lt_one, le_rfl⟩
        isCompact_singleton).mpr ⟨P i, K i, hP i, fun _ hmem ↦ hmem ▸ hi⟩)
  have hx₀_single : x₀ = PiLp.single 2 (0 : Fin 1) (1 : ℝ) := by ext i; fin_cases i; simp [x₀]
  have hx₀_norm : ‖x₀‖ = 1 := by rw [hx₀_single]; simp [PiLp.norm_single]
  have hidx : switchingIndex Nat.zero_lt_two P x₀ z₀ = 0 :=
    switchingIndex_eq_of_le Nat.zero_lt_two P (i := 0) (by simp [z₀])
      (by simp [x₀, z₀, P, Matrix.mulVec, dotProduct])
  have hx1_eq : closedLoopState ab₁.1 ab₁.2 f g 1 x₀ z₀ = (2 : ℝ) • x₀ := by
    rw [closedLoopState_succ, closedLoopState_zero, closedLoopCtrlState_zero]
    dsimp [g]; rw [hidx]
    ext i; fin_cases i; simp [ab₁, K, x₀, Matrix.mulVec, dotProduct]
  have hx1_norm : ‖closedLoopState ab₁.1 ab₁.2 f g 1 x₀ z₀‖ = 2 := by
    rw [hx1_eq, norm_smul, hx₀_norm, Real.norm_of_nonneg (by positivity), mul_one]
  refine ⟨hcomp, hsub, hP, hP_norm, hcov, Set.mem_insert_of_mem ab₀ (Set.mem_singleton ab₁),
    hx₀_norm, hx1_norm, fun c hle ↦ ?_⟩
  rw [hx1_norm, hP_norm 0, hx₀_norm] at hle
  norm_num at hle

end DiscrepancyWitnesses

end Papers.arxiv_2608_19010
