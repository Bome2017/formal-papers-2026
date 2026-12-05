module

public import PaperLib.SetTheory.Ordinal.KetonenSolovayStep

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Le Houérou, Ludovic Patey,
   "Partition theorems for Ketonen-Solovay largeness: Hardy-like version", arXiv:2602.08778
   (v2), https://arxiv.org/abs/2602.08778. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Hardy-like Hierarchy below $\varepsilon_0$ (`arxiv-2602.08778`, Section 2 & Subsection 2.1)

Formalization under standard Lean axioms of the Section 2 ordinal fundamental-sequence lemmas
and Subsection 2.1 ("Hardy-like hierarchy") of Quentin Le Houérou and Ludovic Patey,
*Partition theorems for Ketonen–Solovay largeness: Hardy-like version* (`arXiv:2602.08778v2`).

## Main declarations

- Section 2 recalls (`mesh_evaluation`, `standard_sequence_vs_psn`, `one_step_psn_upper`,
  `one_step_psn_lower`, `one_step_psn_zero_counterexample`, `standard_sequence_vs_psn_two`,
  `basic_arrow_add_left`, `basic_arrow_omega0_opow_mul`, `basic_arrow_succ_step`,
  `basic_arrow_three_zero_counterexample`, `basic_arrow_omega0_opow`,
  `basic_arrow_ksFundSeq_of_lt`): 1-to-1 recalls of `lem:mesh-evaluation`,
  `lem:standard-sequence-vs-psn`, `lem:one-step-psn`, `lem:standard-sequence-vs-psn-2`, and
  `lem:basic-arrow` (1)–(5) from `PaperLib.SetTheory.Ordinal.KetonenSolovay{,Step}`.
- `Papers.arxiv_2602_08778.hardyLike`: the partial Hardy-like hierarchy
  $h_\alpha : \mathbb{N} \rightharpoonup \mathbb{N}$ below $\varepsilon_0$, defined by
  $h_0(x) = x$ and $h_\alpha(x) = h_{\{\alpha\}(x)}(h(x))$ for $0 < \alpha < \varepsilon_0$
  and $x \in A$.
- `Papers.arxiv_2602_08778.hardyLike_zero`, `Papers.arxiv_2602_08778.hardyLike_of_pos`,
  `Papers.arxiv_2602_08778.hardyLike_eq_none_of_notMem`,
  `Papers.arxiv_2602_08778.hardyLike_eq_iterate`: unfolding equations and iteration
  representation $h_\alpha(x) = h^{(n)}(x)$.
- `Papers.arxiv_2602_08778.ksPsn_add_le_of_hardyLike` and
  `Papers.arxiv_2602_08778.ksPsn_add_lt_of_hardyLike`: pseudo-norm lower bound
  $\mathrm{psn}(\alpha) + x \le h_\alpha(x)$ for $x \in \mathbb{N} \setminus \{0\}$, strict
  when $\alpha \ge \omega$ (Lemma `lem:psn-nb-step`, `main.tex:200-204`; with sharpness witness
  `ksPsn_add_le_of_hardyLike_zero_counterexample` at $x = 0$).
- `Papers.arxiv_2602_08778.hardyLike_strictMono`,
  `Papers.arxiv_2602_08778.hardyLike_isSome_of_apply`,
  `Papers.arxiv_2602_08778.hardyLike_le_of_ksStep`,
  `Papers.arxiv_2602_08778.le_of_hardyLike`: monotonicity, domain downward closure along $h$,
  compatibility with Ketonen–Solovay stepping $\beta \Rightarrow_x \alpha$, and domination of $h$
  (Lemma `lem:h-hierarchy` (1)–(4)).
- `Papers.arxiv_2602_08778.hardyLike_add_of_cnfSeparated`: ordinal addition decomposition
  $h_{\beta + \alpha}(x) = h_\beta(h_\alpha(x))$ when $\beta \gg \alpha$
  (Lemma `lem:h-composition`).
-/

public section

namespace Papers.arxiv_2602_08778

universe u

section Section2Recalls

/-- Lemma `lem:mesh-evaluation` (`main.tex:115-117`, Ketonen–Solovay):
for $\alpha, \beta < \varepsilon_0$ with $\beta \gg \alpha$ and $\alpha \ne 0$,
$\{\beta + \alpha\}(x) = \beta + \{\alpha\}(x)$. -/
theorem mesh_evaluation {β α : Ordinal.{u}} (hβ : β < Ordinal.epsilon.{u} 0)
    (hα : α < Ordinal.epsilon.{u} 0) (hsep : Ordinal.CNFSeparated β α) (hα0 : 0 < α) (x : ℕ) :
    Ordinal.ksFundSeq (β + α) x = β + Ordinal.ksFundSeq α x :=
  Ordinal.ksFundSeq_of_cnfSeparated hβ hα hsep hα0 x

/-- Lemma `lem:standard-sequence-vs-psn` (`main.tex:128-130`, Bigorajska–Kotlarski):
for $\alpha < \beta < \varepsilon_0$ and $x \in \mathbb{N} \setminus \{0\}$ with
$\mathrm{psn}(\alpha) < x$, $\{\beta\}(x) \ge \alpha$, with equality iff $\beta = \alpha + 1$. -/
theorem standard_sequence_vs_psn {α β : Ordinal.{u}} (hαβ : α < β)
    (hβ : β < Ordinal.epsilon.{u} 0) {x : ℕ} (hx : Ordinal.ksPsn α < x) :
    α ≤ Ordinal.ksFundSeq β x ∧ (α = Ordinal.ksFundSeq β x ↔ β = α + 1) :=
  Ordinal.le_ksFundSeq_of_ksPsn_lt hαβ hβ hx

/-- Upper bound of Lemma `lem:one-step-psn` (`main.tex:148-150`):
for $\alpha < \varepsilon_0$ and $n \in \mathbb{N}$,
$\mathrm{psn}(\{\alpha\}(n)) \le \max\{\mathrm{psn}(\alpha), n\}$. -/
theorem one_step_psn_upper {α : Ordinal.{u}} (hα : α < Ordinal.epsilon.{u} 0) (n : ℕ) :
    Ordinal.ksPsn (Ordinal.ksFundSeq α n) ≤ max (Ordinal.ksPsn α) n :=
  Ordinal.ksPsn_ksFundSeq_le hα n

/-- Lower bound of Lemma `lem:one-step-psn` (`main.tex:148-150`, with sharp $1 \le n$):
for $\alpha < \varepsilon_0$ and $n \ge 1$,
$\mathrm{psn}(\alpha) - 1 \le \mathrm{psn}(\{\alpha\}(n))$. -/
theorem one_step_psn_lower {α : Ordinal.{u}} (hα : α < Ordinal.epsilon.{u} 0)
    {n : ℕ} (hn : 1 ≤ n) :
    Ordinal.ksPsn α - 1 ≤ Ordinal.ksPsn (Ordinal.ksFundSeq α n) :=
  Ordinal.ksPsn_sub_one_le_ksPsn_ksFundSeq hα hn

/-- Counterexample showing why $1 \le n$ is needed in the lower bound of `lem:one-step-psn`
(`main.tex:148-150`): for $\alpha = \omega^2 < \varepsilon_0$ and $n = 0$,
$\mathrm{psn}(\{\omega^2\}(0)) = 0 < 1 = \mathrm{psn}(\omega^2) - 1$. -/
theorem one_step_psn_zero_counterexample :
    ∃ α : Ordinal.{u},
      α < Ordinal.epsilon.{u} 0 ∧
      Ordinal.ksPsn (Ordinal.ksFundSeq α 0) < Ordinal.ksPsn α - 1 := by
  have h2 : (2 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 := by
    rw [show (2 : Ordinal.{u}) = (Nat.cast 2 : Ordinal.{u}) by simp]
    exact (Ordinal.natCast_lt_omega0 2).trans (Ordinal.omega0_lt_epsilon.{u} 0)
  refine ⟨(Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u}),
    Ordinal.omega0_opow_lt_epsilon0 h2, ?_⟩
  obtain ⟨h1, h0⟩ := Ordinal.ksPsn_ksFundSeq_omega0_sq_zero.{u}
  omega

/-- Lemma `lem:standard-sequence-vs-psn-2` (`main.tex:226-228`, Kotlarski):
for $\alpha \le \beta < \varepsilon_0$ and $x \in \mathbb{N}$ with $\mathrm{psn}(\alpha) < x$,
$\beta \Rightarrow_x \alpha$. -/
theorem standard_sequence_vs_psn_two {α β : Ordinal.{u}} (hαβ : α ≤ β)
    (hβ : β < Ordinal.epsilon.{u} 0) {x : ℕ} (hx : Ordinal.ksPsn α < x) :
    Ordinal.KSStep β x α :=
  Ordinal.ksStep_of_le_of_ksPsn_lt hαβ hβ hx

/-- Lemma `lem:basic-arrow` (1) (`main.tex:248-257`, Ketonen–Solovay):
if $\lambda \gg \alpha$ and $\alpha \Rightarrow_x \beta$, then
$\lambda + \alpha \Rightarrow_x \lambda + \beta$. -/
theorem basic_arrow_add_left {lam α β : Ordinal.{u}} {x : ℕ}
    (hlam : lam < Ordinal.epsilon.{u} 0) (hα : α < Ordinal.epsilon.{u} 0)
    (hsep : Ordinal.CNFSeparated lam α) (h : Ordinal.KSStep α x β) :
    Ordinal.KSStep (lam + α) x (lam + β) :=
  h.add_left hlam hα hsep

/-- Lemma `lem:basic-arrow` (2) (`main.tex:248-257`, Ketonen–Solovay):
for $k \le \ell$, $\omega^\alpha \cdot \ell \Rightarrow_x \omega^\alpha \cdot k$. -/
theorem basic_arrow_omega0_opow_mul {α : Ordinal.{u}} (hα : α < Ordinal.epsilon.{u} 0)
    {k l : ℕ} (hkl : k ≤ l) (x : ℕ) :
    Ordinal.KSStep (Ordinal.omega0 ^ α * (Nat.cast l : Ordinal.{u})) x
      (Ordinal.omega0 ^ α * (Nat.cast k : Ordinal.{u})) :=
  Ordinal.KSStep.omega0_opow_mul hα hkl x

/-- Lemma `lem:basic-arrow` (3) (`main.tex:248-257`, with sharp $1 \le x$):
if $\alpha \Rightarrow_x \beta$, $\beta + 1 < \alpha$, and $x \ge 1$, then
$\alpha \Rightarrow_{x+1} \beta + 1$. -/
theorem basic_arrow_succ_step {α β : Ordinal.{u}} {x : ℕ}
    (hα : α < Ordinal.epsilon.{u} 0) (hx : 1 ≤ x) (h : Ordinal.KSStep α x β)
    (hlt : β + 1 < α) :
    Ordinal.KSStep α (x + 1) (β + 1) :=
  h.succ_step hα hx hlt

/-- Counterexample showing why $1 \le x$ is needed in `lem:basic-arrow` (3)
(`main.tex:248-257`): for $\alpha = \omega^\omega$, $\beta = 1$, and $x = 0$, we have
$\omega^\omega \Rightarrow_0 1$ and $1 + 1 < \omega^\omega$, yet
$\neg (\omega^\omega \Rightarrow_1 2)$. -/
theorem basic_arrow_three_zero_counterexample :
    ∃ α β : Ordinal.{u},
      α < Ordinal.epsilon.{u} 0 ∧ β < Ordinal.epsilon.{u} 0 ∧
      Ordinal.KSStep α 0 β ∧ β + 1 < α ∧ ¬ Ordinal.KSStep α (0 + 1) (β + 1) := by
  have hω_eps : (Ordinal.omega0 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.omega0_lt_epsilon.{u} 0
  have h1_eps : (1 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 := Ordinal.one_lt_omega0.trans hω_eps
  refine ⟨(Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u}), 1,
    Ordinal.omega0_opow_lt_epsilon0 hω_eps, h1_eps, ?_, ?_, ?_⟩
  · have hks0 : Ordinal.ksFundSeq ((Ordinal.omega0 : Ordinal.{u}) ^ (Ordinal.omega0 : Ordinal.{u}))
        0 = 1 := by
      rw [Ordinal.ksFundSeq_opow_limit hω_eps Ordinal.isSuccLimit_omega0 0]
      have hω0 : Ordinal.ksFundSeq (Ordinal.omega0 : Ordinal.{u}) 0 = 0 := by
        have hωeq : (Ordinal.omega0 : Ordinal.{u}) = Ordinal.omega0 ^ ((0 : Ordinal.{u}) + 1) := by
          simp
        rw [hωeq, Ordinal.ksFundSeq_opow_succ (Ordinal.epsilon_pos.{u} 0) 0]
        simp
      rw [hω0, Ordinal.opow_zero]
    exact Ordinal.KSStep.step (by rw [hks0]; exact Ordinal.KSStep.refl 1 0)
  · have h2ω : (1 : Ordinal.{u}) + 1 < Ordinal.omega0 := by
      rw [one_add_one_eq_two, show (2 : Ordinal.{u}) = (Nat.cast 2 : Ordinal.{u}) by simp]
      exact Ordinal.natCast_lt_omega0 2
    exact h2ω.trans_le (Ordinal.left_le_opow Ordinal.omega0 Ordinal.omega0_pos)
  · rw [zero_add, one_add_one_eq_two]
    exact Ordinal.not_ksStep_omega0_opow_omega0_one_two.{u}

/-- Lemma `lem:basic-arrow` (4) (`main.tex:248-257`, Ketonen–Solovay):
if $\alpha \Rightarrow_x \beta$ and $x \ge 1$, then $\omega^\alpha \Rightarrow_x \omega^\beta$. -/
theorem basic_arrow_omega0_opow {α β : Ordinal.{u}} {x : ℕ}
    (hα : α < Ordinal.epsilon.{u} 0) (hx : 1 ≤ x) (h : Ordinal.KSStep α x β) :
    Ordinal.KSStep (Ordinal.omega0 ^ α) x (Ordinal.omega0 ^ β) :=
  h.omega0_opow hα hx

/-- Lemma `lem:basic-arrow` (5) (`main.tex:248-257`, Ketonen–Solovay):
if $x \ge 1$ and $k \le \ell$, then $\{\alpha\}(\ell) \Rightarrow_x \{\alpha\}(k)$. -/
theorem basic_arrow_ksFundSeq_of_lt {α : Ordinal.{u}} (hα : α < Ordinal.epsilon.{u} 0)
    {x k l : ℕ} (hx : 1 ≤ x) (hkl : k ≤ l) :
    Ordinal.KSStep (Ordinal.ksFundSeq α l) x (Ordinal.ksFundSeq α k) :=
  Ordinal.KSStep.ksFundSeq_of_lt hα hx hkl

end Section2Recalls

section DefinitionAndUnfolding

/-- The Hardy-like hierarchy $h_\alpha : \mathbb{N} \rightharpoonup \mathbb{N}$ associated to
a partial map represented by `(h : ℕ → ℕ)` on domain `(A : Set ℕ)` and an ordinal
$\alpha < \varepsilon_0$:
- $h_0(x) = x$,
- for $0 < \alpha < \varepsilon_0$, $h_\alpha(x) = h_{\{\alpha\}(x)}(h(x))$ when $x \in A$ and
  undefined (`none`) otherwise,
- for $\varepsilon_0 \le \alpha$, undefined (`none`). -/
noncomputable def hardyLike (h : ℕ → ℕ) (A : Set ℕ) : Ordinal.{u} → ℕ → Option ℕ :=
  WellFoundedLT.fix fun α rec x ↦ by
    classical
    exact if hα0 : α = 0 then
      some x
    else if hα : α < Ordinal.epsilon.{u} 0 then
      if x ∈ A then
        rec (Ordinal.ksFundSeq α x) (Ordinal.ksFundSeq_lt (pos_iff_ne_zero.mpr hα0) hα x) (h x)
      else
        none
    else
      none

/-- Base case of the Hardy-like hierarchy: $h_0(x) = x$. -/
@[simp, grind =]
theorem hardyLike_zero (h : ℕ → ℕ) (A : Set ℕ) (x : ℕ) :
    hardyLike h A 0 x = some x := by
  rw [hardyLike, WellFoundedLT.fix_eq]
  simp

/-- Unfolding equation for the Hardy-like hierarchy at $0 < \alpha < \varepsilon_0$. -/
theorem hardyLike_of_pos {h : ℕ → ℕ} {A : Set ℕ} {α : Ordinal.{u}}
    (hα0 : 0 < α) (hα : α < Ordinal.epsilon.{u} 0) (x : ℕ) [Decidable (x ∈ A)] :
    hardyLike h A α x =
      if x ∈ A then hardyLike h A (Ordinal.ksFundSeq α x) (h x) else none := by
  rw [hardyLike, WellFoundedLT.fix_eq]
  simp only [hα0.ne', ↓reduceDIte, hα]

/-- Unfolding equation for `hardyLike` at $0 < \alpha < \varepsilon_0$ when $x \in A$. -/
theorem hardyLike_of_pos_of_mem {h : ℕ → ℕ} {A : Set ℕ} {α : Ordinal.{u}}
    (hα0 : 0 < α) (hα : α < Ordinal.epsilon.{u} 0) {x : ℕ} (hx : x ∈ A) :
    hardyLike h A α x = hardyLike h A (Ordinal.ksFundSeq α x) (h x) := by
  classical
  rw [hardyLike_of_pos hα0 hα x]
  simp [hx]

/-- For every $\alpha > 0$, if $x \notin A$ then $h_\alpha(x)$ is undefined. -/
theorem hardyLike_eq_none_of_notMem {h : ℕ → ℕ} {A : Set ℕ} {α : Ordinal.{u}}
    (hα0 : 0 < α) {x : ℕ} (hx : x ∉ A) :
    hardyLike h A α x = none := by
  rw [hardyLike, WellFoundedLT.fix_eq]
  simp only [hα0.ne', ↓reduceDIte]
  split_ifs <;> simp_all

/-- For $\varepsilon_0 \le \alpha$, $h_\alpha(x)$ is undefined (`none`). -/
@[simp, grind =]
theorem hardyLike_eq_none_of_epsilon0_le {h : ℕ → ℕ} {A : Set ℕ} {α : Ordinal.{u}}
    (hα : Ordinal.epsilon.{u} 0 ≤ α) (x : ℕ) :
    hardyLike h A α x = none := by
  rw [hardyLike, WellFoundedLT.fix_eq]
  have hne : α ≠ 0 := ((Ordinal.epsilon_pos.{u} 0).trans_le hα).ne'
  simp [hne, not_lt_of_ge hα]

/-- At $\alpha = 1$, $h_1(x) = h(x)$ for every $x \in A$. -/
theorem hardyLike_one_of_mem {h : ℕ → ℕ} {A : Set ℕ} {x : ℕ} (hx : x ∈ A) :
    hardyLike h A (1 : Ordinal.{u}) x = some (h x) := by
  have h10 : (0 : Ordinal.{u}) < 1 := zero_lt_one
  have h1eps : (1 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.one_lt_omega0.trans (Ordinal.omega0_lt_epsilon.{u} 0)
  rw [hardyLike_of_pos_of_mem h10 h1eps hx]
  have hks : Ordinal.ksFundSeq (1 : Ordinal.{u}) x = 0 := by
    have h01 : (1 : Ordinal.{u}) = (0 : Ordinal.{u}) + 1 := (zero_add 1).symm
    rw [h01, Ordinal.ksFundSeq_add_one (Ordinal.epsilon_pos.{u} 0) x]
  rw [hks, hardyLike_zero]

/-- If $h_\alpha(x)$ is defined for $\alpha > 0$, then $x \in A$. -/
theorem mem_of_hardyLike_of_pos {h : ℕ → ℕ} {A : Set ℕ} {α : Ordinal.{u}}
    (hα0 : 0 < α) {x y : ℕ} (hy : hardyLike h A α x = some y) :
    x ∈ A := by
  by_contra hx
  rw [hardyLike_eq_none_of_notMem hα0 hx] at hy
  cases hy

/-- If $h_\alpha(x)$ is defined, then $\alpha < \varepsilon_0$. -/
theorem lt_epsilon0_of_hardyLike {h : ℕ → ℕ} {A : Set ℕ} {α : Ordinal.{u}}
    {x y : ℕ} (hy : hardyLike h A α x = some y) :
    α < Ordinal.epsilon.{u} 0 := by
  by_contra! hge
  rw [hardyLike_eq_none_of_epsilon0_le hge x] at hy
  cases hy

/-- Every defined value $h_\alpha(x) = y$ is an iterate $h^{(n)}(x)$ for some
$n \in \mathbb{N}$. -/
theorem hardyLike_eq_iterate {h : ℕ → ℕ} {A : Set ℕ} {α : Ordinal.{u}} {x y : ℕ}
    (hy : hardyLike h A α x = some y) :
    ∃ n : ℕ, y = h^[n] x := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hα0
    · rw [hardyLike_zero, Option.some.injEq] at hy
      exact ⟨0, hy.symm⟩
    · have hα : α < Ordinal.epsilon.{u} 0 := lt_epsilon0_of_hardyLike hy
      have hxA : x ∈ A := mem_of_hardyLike_of_pos hα0 hy
      rw [hardyLike_of_pos_of_mem hα0 hα hxA] at hy
      obtain ⟨n, hn⟩ := ih (Ordinal.ksFundSeq α x) (Ordinal.ksFundSeq_lt hα0 hα x) hy
      exact ⟨n + 1, hn.trans (Function.iterate_succ_apply h n x).symm⟩

/-- Evaluation at finite ordinal $n \in \mathbb{N}$ when the first $n$ iterates of $x$ lie in
$A$: $h_n(x) = h^{(n)}(x)$. -/
theorem hardyLike_natCast_of_iterate {h : ℕ → ℕ} {A : Set ℕ} {n x : ℕ}
    (hmem : ∀ k < n, h^[k] x ∈ A) :
    hardyLike h A (Nat.cast n : Ordinal.{u}) x = some (h^[n] x) := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    have hpos : (0 : Ordinal.{u}) < (Nat.cast (m + 1) : Ordinal.{u}) :=
      Nat.cast_lt.mpr (Nat.succ_pos m)
    have heps : (Nat.cast (m + 1) : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
      (Ordinal.natCast_lt_omega0 (m + 1)).trans (Ordinal.omega0_lt_epsilon.{u} 0)
    have hxA : x ∈ A := by simpa using hmem 0 (Nat.succ_pos m)
    rw [hardyLike_of_pos_of_mem hpos heps hxA]
    have hks : Ordinal.ksFundSeq (Nat.cast (m + 1) : Ordinal.{u}) x =
        (Nat.cast m : Ordinal.{u}) := by
      rw [Nat.cast_succ]
      exact Ordinal.ksFundSeq_add_one
        ((Ordinal.natCast_lt_omega0 m).trans (Ordinal.omega0_lt_epsilon.{u} 0)) x
    rw [hks, Function.iterate_succ_apply]
    refine ih fun k hk ↦ ?_
    rw [← Function.iterate_succ_apply]
    exact hmem (k + 1) (Nat.succ_lt_succ hk)

/-- If $h(a) > a$ for all $a \in A$, then $x \le h_\alpha(x)$ whenever $h_\alpha(x)$ is
defined. -/
theorem hardyLike_self_le {h : ℕ → ℕ} {A : Set ℕ} (hgt : ∀ a ∈ A, a < h a)
    {α : Ordinal.{u}} {x y : ℕ} (hy : hardyLike h A α x = some y) :
    x ≤ y := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hα0
    · rw [hardyLike_zero, Option.some.injEq] at hy
      exact hy.le
    · have hα : α < Ordinal.epsilon.{u} 0 := lt_epsilon0_of_hardyLike hy
      have hxA : x ∈ A := mem_of_hardyLike_of_pos hα0 hy
      rw [hardyLike_of_pos_of_mem hα0 hα hxA] at hy
      have hih := ih (Ordinal.ksFundSeq α x) (Ordinal.ksFundSeq_lt hα0 hα x) hy
      exact (hgt x hxA).le.trans hih

end DefinitionAndUnfolding

section PseudoNormLowerBound

/-- Lemma `lem:psn-nb-step` (`main.tex:200-204`, part 1) of Le Houérou–Patey: if $h(a) > a$ for
all $a \in A$, $\alpha < \varepsilon_0$, $x \in \mathbb{N} \setminus \{0\}$, and
$h_\alpha(x) = y$, then $\mathrm{psn}(\alpha) + x \le y$. -/
theorem ksPsn_add_le_of_hardyLike {h : ℕ → ℕ} {A : Set ℕ} (hgt : ∀ a ∈ A, a < h a)
    {α : Ordinal.{u}} (hα : α < Ordinal.epsilon.{u} 0) {x y : ℕ} (hx : 1 ≤ x)
    (hy : hardyLike h A α x = some y) :
    Ordinal.ksPsn α + x ≤ y := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hα0
    · rw [hardyLike_zero, Option.some.injEq] at hy
      subst hy
      simp
    · have hxA : x ∈ A := mem_of_hardyLike_of_pos hα0 hy
      rw [hardyLike_of_pos_of_mem hα0 hα hxA] at hy
      have hlt : Ordinal.ksFundSeq α x < α := Ordinal.ksFundSeq_lt hα0 hα x
      have hlt_eps : Ordinal.ksFundSeq α x < Ordinal.epsilon.{u} 0 := hlt.trans hα
      have hhx_pos : 1 ≤ h x := le_trans (by omega) (hgt x hxA)
      have hih := ih (Ordinal.ksFundSeq α x) hlt hlt_eps hhx_pos hy
      have hpsn := Ordinal.ksPsn_sub_one_le_ksPsn_ksFundSeq hα hx
      have hstep : x + 1 ≤ h x := hgt x hxA
      omega

private lemma omega0_le_ksFundSeq_of_omega0_lt {α : Ordinal.{u}}
    (hω : (Ordinal.omega0 : Ordinal.{u}) < α) (hα : α < Ordinal.epsilon.{u} 0)
    {x : ℕ} (hx : 1 ≤ x) :
    (Ordinal.omega0 : Ordinal.{u}) ≤ Ordinal.ksFundSeq α x := by
  have hα0 : 0 < α := Ordinal.omega0_pos.trans hω
  by_cases hγ0 : Ordinal.shortCNFExp α = 0
  · rw [Ordinal.ksFundSeq_of_shortCNFExp_eq_zero hα0 hα hγ0]
    by_contra hlt
    push Not at hlt
    have hα_eq : α = Ordinal.shortCNFBase α + 1 := by
      have h := Ordinal.shortCNF_eq hα0
      rwa [hγ0, Ordinal.opow_zero] at h
    have hα_lt : α < Ordinal.omega0 := by
      rw [hα_eq]
      exact Ordinal.isSuccLimit_omega0.add_one_lt hlt
    exact not_lt_of_gt hω hα_lt
  · have hγ_lt : Ordinal.shortCNFExp α < α := Ordinal.shortCNFExp_lt_of_lt_epsilon0 hα0 hα
    have hγ_eps : Ordinal.shortCNFExp α < Ordinal.epsilon.{u} 0 := hγ_lt.trans hα
    by_cases hlim : Order.IsSuccLimit (Ordinal.shortCNFExp α)
    · rw [Ordinal.ksFundSeq_of_isSuccLimit_shortCNFExp hα0 hα hlim]
      have h1_lt : (1 : Ordinal.{u}) < Ordinal.shortCNFExp α :=
        Ordinal.one_lt_omega0.trans_le (Ordinal.omega0_le_of_isSuccLimit hlim)
      have hks_pos : (0 : Ordinal.{u}) < Ordinal.ksFundSeq (Ordinal.shortCNFExp α) x :=
        Ordinal.ksFundSeq_pos h1_lt hγ_eps hx
      have h1_le : (1 : Ordinal.{u}) ≤ Ordinal.ksFundSeq (Ordinal.shortCNFExp α) x :=
        Order.one_le_iff_pos.mpr hks_pos
      calc (Ordinal.omega0 : Ordinal.{u})
          = Ordinal.omega0 ^ (1 : Ordinal.{u}) := (Ordinal.opow_one _).symm
        _ ≤ Ordinal.omega0 ^ Ordinal.ksFundSeq (Ordinal.shortCNFExp α) x :=
            Ordinal.opow_le_opow_right Ordinal.omega0_pos h1_le
        _ ≤ Ordinal.shortCNFBase α +
              Ordinal.omega0 ^ Ordinal.ksFundSeq (Ordinal.shortCNFExp α) x :=
            le_add_of_nonneg_left (zero_le (a := _))
    · rw [Ordinal.ksFundSeq_of_succ_shortCNFExp hα0 hα hγ0 hlim]
      set δ : Ordinal.{u} := Ordinal.ordPred (Ordinal.shortCNFExp α)
      have hδ_succ : δ + 1 = Ordinal.shortCNFExp α := by
        induction hγ : Ordinal.shortCNFExp α using Ordinal.limitRecOn with
        | zero => exact (hγ0 hγ).elim
        | add_one τ _ => simp [δ, hγ]
        | limit τ hτ _ => exact (hlim (hγ ▸ hτ)).elim
      rcases eq_or_lt_of_le (zero_le (a := δ)) with hδ0 | hδ_pos
      · have hγ1 : Ordinal.shortCNFExp α = 1 := by rw [← hδ_succ, ← hδ0, zero_add]
        have hbase_pos : 0 < Ordinal.shortCNFBase α := by
          rcases eq_or_lt_of_le (zero_le (a := Ordinal.shortCNFBase α)) with hb0 | hb_pos
          · have hα_eq : α = Ordinal.omega0 := by
              have h := Ordinal.shortCNF_eq hα0
              rw [← hb0, zero_add, hγ1, Ordinal.opow_one] at h
              exact h
            exact (hω.ne hα_eq.symm).elim
          · exact hb_pos
        have hsep := Ordinal.cnfSeparated_shortCNF α
        rw [hγ1, Ordinal.cnfSeparated_opow_right_iff] at hsep
        have hexp_ge : (1 : Ordinal.{u}) ≤ Ordinal.shortCNFExp (Ordinal.shortCNFBase α) := by
          rcases hsep with hb0 | hb
          · exact (hbase_pos.ne' hb0).elim
          · exact hb _ (Ordinal.shortCNFExp_mem_support hbase_pos)
        calc (Ordinal.omega0 : Ordinal.{u})
            = Ordinal.omega0 ^ (1 : Ordinal.{u}) := (Ordinal.opow_one _).symm
          _ ≤ Ordinal.omega0 ^ Ordinal.shortCNFExp (Ordinal.shortCNFBase α) :=
              Ordinal.opow_le_opow_right Ordinal.omega0_pos hexp_ge
          _ ≤ Ordinal.shortCNFBase (Ordinal.shortCNFBase α) +
                Ordinal.omega0 ^ Ordinal.shortCNFExp (Ordinal.shortCNFBase α) :=
              le_add_of_nonneg_left (zero_le (a := _))
          _ = Ordinal.shortCNFBase α := (Ordinal.shortCNF_eq hbase_pos).symm
          _ ≤ Ordinal.shortCNFBase α + Ordinal.omega0 ^ δ * (Nat.cast x : Ordinal.{u}) :=
              le_self_add
      · have h1_le_δ : (1 : Ordinal.{u}) ≤ δ := Order.one_le_iff_pos.mpr hδ_pos
        have h1_le_x : (1 : Ordinal.{u}) ≤ (Nat.cast x : Ordinal.{u}) := by
          simpa using (Nat.cast_le (α := Ordinal.{u})).mpr hx
        calc (Ordinal.omega0 : Ordinal.{u})
            = Ordinal.omega0 ^ (1 : Ordinal.{u}) * 1 := by simp
          _ ≤ Ordinal.omega0 ^ δ * (Nat.cast x : Ordinal.{u}) :=
              mul_le_mul' (Ordinal.opow_le_opow_right Ordinal.omega0_pos h1_le_δ) h1_le_x
          _ ≤ Ordinal.shortCNFBase α + Ordinal.omega0 ^ δ * (Nat.cast x : Ordinal.{u}) :=
              le_add_of_nonneg_left (zero_le (a := _))

/-- Lemma `lem:psn-nb-step` (`main.tex:200-204`, part 2, strictness for $\alpha \ge \omega$) of
Le Houérou–Patey: if $h(a) > a$ for all $a \in A$, $\omega \le \alpha < \varepsilon_0$,
$x \in \mathbb{N} \setminus \{0\}$, and $h_\alpha(x) = y$, then
$\mathrm{psn}(\alpha) + x < y$. -/
theorem ksPsn_add_lt_of_hardyLike {h : ℕ → ℕ} {A : Set ℕ} (hgt : ∀ a ∈ A, a < h a)
    {α : Ordinal.{u}} (hω : (Ordinal.omega0 : Ordinal.{u}) ≤ α)
    (hα : α < Ordinal.epsilon.{u} 0) {x y : ℕ} (hx : 1 ≤ x)
    (hy : hardyLike h A α x = some y) :
    Ordinal.ksPsn α + x < y := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rcases eq_or_lt_of_le hω with rfl | hω_lt
    · have hxA : x ∈ A := mem_of_hardyLike_of_pos Ordinal.omega0_pos hy
      rw [hardyLike_of_pos_of_mem Ordinal.omega0_pos hα hxA] at hy
      have hksω : Ordinal.ksFundSeq (Ordinal.omega0 : Ordinal.{u}) x =
          (Nat.cast x : Ordinal.{u}) := by
        have hωeq : (Ordinal.omega0 : Ordinal.{u}) = Ordinal.omega0 ^ ((0 : Ordinal.{u}) + 1) := by
          simp
        rw [hωeq, Ordinal.ksFundSeq_opow_succ (Ordinal.epsilon_pos.{u} 0) x]
        simp
      rw [hksω] at hy
      have hx_eps : (Nat.cast x : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
        (Ordinal.natCast_lt_omega0 x).trans (Ordinal.omega0_lt_epsilon.{u} 0)
      have hhx_pos : 1 ≤ h x := le_trans (by omega) (hgt x hxA)
      have hle := ksPsn_add_le_of_hardyLike hgt hx_eps hhx_pos hy
      rw [Ordinal.ksPsn_natCast] at hle
      have hpsnω : Ordinal.ksPsn (Ordinal.omega0 : Ordinal.{u}) = 1 := by
        have h1_eps : (1 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
          Ordinal.one_lt_omega0.trans (Ordinal.omega0_lt_epsilon.{u} 0)
        have hω1 : (Ordinal.omega0 : Ordinal.{u}) = Ordinal.omega0 ^ (1 : Ordinal.{u}) :=
          (Ordinal.opow_one _).symm
        rw [hω1, Ordinal.ksPsn_omega0_opow h1_eps,
          show (1 : Ordinal.{u}) = (Nat.cast 1 : Ordinal.{u}) by simp, Ordinal.ksPsn_natCast]
        simp
      rw [hpsnω]
      have hstep : x + 1 ≤ h x := hgt x hxA
      omega
    · have hα0 : 0 < α := Ordinal.omega0_pos.trans hω_lt
      have hxA : x ∈ A := mem_of_hardyLike_of_pos hα0 hy
      rw [hardyLike_of_pos_of_mem hα0 hα hxA] at hy
      have hlt : Ordinal.ksFundSeq α x < α := Ordinal.ksFundSeq_lt hα0 hα x
      have hlt_eps : Ordinal.ksFundSeq α x < Ordinal.epsilon.{u} 0 := hlt.trans hα
      have hω_ks : (Ordinal.omega0 : Ordinal.{u}) ≤ Ordinal.ksFundSeq α x :=
        omega0_le_ksFundSeq_of_omega0_lt hω_lt hα hx
      have hhx_pos : 1 ≤ h x := le_trans (by omega) (hgt x hxA)
      have hih := ih (Ordinal.ksFundSeq α x) hlt hω_ks hlt_eps hhx_pos hy
      have hpsn := Ordinal.ksPsn_sub_one_le_ksPsn_ksFundSeq hα hx
      have hstep : x + 1 ≤ h x := hgt x hxA
      omega

/-- Sharpness witness showing why $x \in \mathbb{N} \setminus \{0\}$ is necessary in
`ksPsn_add_le_of_hardyLike`: for $A = \{0\}$, $h(n) = n + 1$, and $\alpha = \omega^2$, we have
$\mathrm{psn}(\omega^2) + 0 = 2$ whereas $h_{\omega^2}(0) = 1$. -/
theorem ksPsn_add_le_of_hardyLike_zero_counterexample :
    ∃ (h : ℕ → ℕ) (A : Set ℕ) (y : ℕ),
      (∀ a ∈ A, a < h a) ∧
      hardyLike h A ((Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u})) 0 = some y ∧
      y < Ordinal.ksPsn ((Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u})) + 0 := by
  have h2 : (2 : Ordinal.{u}) = (Nat.cast 2 : Ordinal.{u}) := by simp
  have h2_eps : (2 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 := by
    rw [h2]
    exact (Ordinal.natCast_lt_omega0 2).trans (Ordinal.omega0_lt_epsilon.{u} 0)
  refine ⟨fun n ↦ n + 1, {0}, 1, fun a _ ↦ Nat.lt_succ_self a, ?_, ?_⟩
  · have hpos : (0 : Ordinal.{u}) < (Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u}) :=
      Ordinal.opow_pos _ Ordinal.omega0_pos
    have heps : (Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
      Ordinal.omega0_opow_lt_epsilon0 h2_eps
    rw [hardyLike_of_pos_of_mem hpos heps (Set.mem_singleton 0)]
    have hks0 :
        Ordinal.ksFundSeq ((Ordinal.omega0 : Ordinal.{u}) ^ (2 : Ordinal.{u})) 0 = 0 := by
      have h11 : (2 : Ordinal.{u}) = 1 + 1 := one_add_one_eq_two.symm
      have h1_eps : (1 : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
        Ordinal.one_lt_omega0.trans (Ordinal.omega0_lt_epsilon.{u} 0)
      rw [h11, Ordinal.ksFundSeq_opow_succ h1_eps 0, Nat.cast_zero, mul_zero]
    rw [hks0, hardyLike_zero]
  · rw [Ordinal.ksPsn_omega0_opow h2_eps, h2, Ordinal.ksPsn_natCast]
    simp

end PseudoNormLowerBound

section HierarchyProperties

private lemma hardyLike_hierarchy_mutual {h : ℕ → ℕ} {A : Set ℕ}
    (hmono : StrictMonoOn h A) (hgt : ∀ a ∈ A, a < h a)
    {β : Ordinal.{u}} (hβ0 : 0 < β) (hβ : β < Ordinal.epsilon.{u} 0) :
    (∀ x y u v : ℕ, x < y → hardyLike h A β x = some u → hardyLike h A β y = some v → u < v) ∧
    (∀ x : ℕ, x ∈ A → (hardyLike h A β (h x)).isSome → (hardyLike h A β x).isSome) ∧
    (∀ (α : Ordinal.{u}) (x v : ℕ), 0 < α → Ordinal.KSStep β x α →
      hardyLike h A β x = some v → ∃ u ≤ v, hardyLike h A α x = some u) := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    have h1le : (1 : Ordinal.{u}) ≤ β := Order.one_le_iff_pos.mpr hβ0
    rcases eq_or_lt_of_le h1le with rfl | hβ1
    · refine ⟨?_, ?_, ?_⟩
      · intro x y u v hxy hu hv
        have hxA : x ∈ A := mem_of_hardyLike_of_pos zero_lt_one hu
        have hyA : y ∈ A := mem_of_hardyLike_of_pos zero_lt_one hv
        rw [hardyLike_one_of_mem hxA, Option.some.injEq] at hu
        rw [hardyLike_one_of_mem hyA, Option.some.injEq] at hv
        rw [← hu, ← hv]
        exact hmono hxA hyA hxy
      · intro x hxA _
        rw [hardyLike_one_of_mem hxA]
        rfl
      · intro α x v hα0 hstep hv
        cases hstep with
        | refl => exact ⟨v, le_rfl, hv⟩
        | @step _ _ _ hstep' =>
          have hks1 : Ordinal.ksFundSeq (1 : Ordinal.{u}) x = 0 := by
            have h01 : (1 : Ordinal.{u}) = (0 : Ordinal.{u}) + 1 := (zero_add 1).symm
            rw [h01, Ordinal.ksFundSeq_add_one (Ordinal.epsilon_pos.{u} 0) x]
          rw [hks1] at hstep'
          exact (not_lt_of_ge (hstep'.le (Ordinal.epsilon_pos.{u} 0)) hα0).elim
    · have ih_lt : ∀ {γ : Ordinal.{u}}, γ < β → 0 < γ →
          (∀ x y u v : ℕ, x < y → hardyLike h A γ x = some u →
            hardyLike h A γ y = some v → u < v) ∧
          (∀ x : ℕ, x ∈ A → (hardyLike h A γ (h x)).isSome → (hardyLike h A γ x).isSome) ∧
          (∀ (α : Ordinal.{u}) (x v : ℕ), 0 < α → Ordinal.KSStep γ x α →
            hardyLike h A γ x = some v → ∃ u ≤ v, hardyLike h A α x = some u) :=
        fun hγβ hγ0 ↦ ih _ hγβ hγ0 (hγβ.trans hβ)
      have h1 : ∀ x y u v : ℕ, x < y →
          hardyLike h A β x = some u → hardyLike h A β y = some v → u < v := by
        intro x y u v hxy hu hv
        have hxA : x ∈ A := mem_of_hardyLike_of_pos hβ0 hu
        have hyA : y ∈ A := mem_of_hardyLike_of_pos hβ0 hv
        rw [hardyLike_of_pos_of_mem hβ0 hβ hxA] at hu
        rw [hardyLike_of_pos_of_mem hβ0 hβ hyA] at hv
        have hhxy : h x < h y := hmono hxA hyA hxy
        have hy1 : 1 ≤ y := Nat.succ_le_of_lt ((Nat.zero_le x).trans_lt hxy)
        have hhy1 : 1 ≤ h y := hy1.trans (hgt y hyA).le
        have hksy_pos : 0 < Ordinal.ksFundSeq β y := Ordinal.ksFundSeq_pos hβ1 hβ hy1
        have hksy_lt : Ordinal.ksFundSeq β y < β := Ordinal.ksFundSeq_lt hβ0 hβ y
        rcases eq_or_lt_of_le (zero_le (a := Ordinal.ksFundSeq β x)) with hksx0 | hksx_pos
        · rw [← hksx0, hardyLike_zero, Option.some.injEq] at hu
          have hhy_le_v : h y ≤ v := hardyLike_self_le hgt hv
          exact hu ▸ hhxy.trans_le hhy_le_v
        · have hksx_lt : Ordinal.ksFundSeq β x < β := Ordinal.ksFundSeq_lt hβ0 hβ x
          have hks_step : Ordinal.KSStep (Ordinal.ksFundSeq β y) (h y) (Ordinal.ksFundSeq β x) :=
            Ordinal.KSStep.ksFundSeq_of_lt hβ hhy1 hxy.le
          obtain ⟨w, hw_le_v, hw⟩ :=
            (ih_lt hksy_lt hksy_pos).2.2 (Ordinal.ksFundSeq β x) (h y) v hksx_pos hks_step hv
          have hu_lt_w : u < w := (ih_lt hksx_lt hksx_pos).1 (h x) (h y) u w hhxy hu hw
          exact hu_lt_w.trans_le hw_le_v
      have h2 : ∀ x : ℕ, x ∈ A → (hardyLike h A β (h x)).isSome → (hardyLike h A β x).isSome := by
        intro x hxA hhx_some
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hhx_some
        have hhx1 : 1 ≤ h x := Nat.succ_le_of_lt ((Nat.zero_le x).trans_lt (hgt x hxA))
        have hkshx_pos : 0 < Ordinal.ksFundSeq β (h x) := Ordinal.ksFundSeq_pos hβ1 hβ hhx1
        have hkshx_lt : Ordinal.ksFundSeq β (h x) < β := Ordinal.ksFundSeq_lt hβ0 hβ (h x)
        have hhxA : h x ∈ A := mem_of_hardyLike_of_pos hβ0 hv
        rw [hardyLike_of_pos_of_mem hβ0 hβ hhxA] at hv
        have hw_some : (hardyLike h A (Ordinal.ksFundSeq β (h x)) (h x)).isSome :=
          (ih_lt hkshx_lt hkshx_pos).2.1 (h x) hhxA (Option.isSome_iff_exists.mpr ⟨v, hv⟩)
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hw_some
        rw [hardyLike_of_pos_of_mem hβ0 hβ hxA]
        rcases eq_or_lt_of_le (zero_le (a := Ordinal.ksFundSeq β x)) with hksx0 | hksx_pos
        · rw [← hksx0, hardyLike_zero]
          rfl
        · have hks_step :
              Ordinal.KSStep (Ordinal.ksFundSeq β (h x)) (h x) (Ordinal.ksFundSeq β x) :=
            Ordinal.KSStep.ksFundSeq_of_lt hβ hhx1 (hgt x hxA).le
          obtain ⟨u, _, hu⟩ :=
            (ih_lt hkshx_lt hkshx_pos).2.2 (Ordinal.ksFundSeq β x) (h x) w hksx_pos hks_step hw
          exact Option.isSome_iff_exists.mpr ⟨u, hu⟩
      have h3 : ∀ (α : Ordinal.{u}) (x v : ℕ), 0 < α → Ordinal.KSStep β x α →
          hardyLike h A β x = some v → ∃ u ≤ v, hardyLike h A α x = some u := by
        intro α x v hα0 hstep hv
        cases hstep with
        | refl => exact ⟨v, le_rfl, hv⟩
        | @step _ _ _ hstep' =>
          have hksx_lt : Ordinal.ksFundSeq β x < β := Ordinal.ksFundSeq_lt hβ0 hβ x
          have hα_le : α ≤ Ordinal.ksFundSeq β x := hstep'.le (hksx_lt.trans hβ)
          have hksx_pos : 0 < Ordinal.ksFundSeq β x := hα0.trans_le hα_le
          have hxA : x ∈ A := mem_of_hardyLike_of_pos hβ0 hv
          rw [hardyLike_of_pos_of_mem hβ0 hβ hxA] at hv
          have hw_some : (hardyLike h A (Ordinal.ksFundSeq β x) x).isSome :=
            (ih_lt hksx_lt hksx_pos).2.1 x hxA (Option.isSome_iff_exists.mpr ⟨v, hv⟩)
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hw_some
          have hw_lt_v : w < v :=
            (ih_lt hksx_lt hksx_pos).1 x (h x) w v (hgt x hxA) hw hv
          obtain ⟨u, hu_le_w, hu⟩ :=
            (ih_lt hksx_lt hksx_pos).2.2 α x w hα0 hstep' hw
          exact ⟨u, hu_le_w.trans hw_lt_v.le, hu⟩
      exact ⟨h1, h2, h3⟩

/-- Lemma `lem:h-hierarchy` (1) of Le Houérou–Patey: for $0 < \beta < \varepsilon_0$, $h_\beta$
is strictly increasing on its domain. -/
theorem hardyLike_strictMono {h : ℕ → ℕ} {A : Set ℕ}
    (hmono : StrictMonoOn h A) (hgt : ∀ a ∈ A, a < h a)
    {β : Ordinal.{u}} (hβ0 : 0 < β) (hβ : β < Ordinal.epsilon.{u} 0)
    {x y u v : ℕ} (hxy : x < y)
    (hu : hardyLike h A β x = some u) (hv : hardyLike h A β y = some v) :
    u < v :=
  (hardyLike_hierarchy_mutual hmono hgt hβ0 hβ).1 x y u v hxy hu hv

/-- Lemma `lem:h-hierarchy` (2) of Le Houérou–Patey: for $0 < \beta < \varepsilon_0$, if
$x \in A$ and $h(x) \in \mathrm{dom}(h_\beta)$, then $x \in \mathrm{dom}(h_\beta)$. -/
theorem hardyLike_isSome_of_apply {h : ℕ → ℕ} {A : Set ℕ}
    (hmono : StrictMonoOn h A) (hgt : ∀ a ∈ A, a < h a)
    {β : Ordinal.{u}} (hβ0 : 0 < β) (hβ : β < Ordinal.epsilon.{u} 0)
    {x : ℕ} (hx : x ∈ A) (hhx : (hardyLike h A β (h x)).isSome) :
    (hardyLike h A β x).isSome :=
  (hardyLike_hierarchy_mutual hmono hgt hβ0 hβ).2.1 x hx hhx

/-- Lemma `lem:h-hierarchy` (3) of Le Houérou–Patey: for $0 < \alpha, \beta < \varepsilon_0$, if
$\beta \Rightarrow_x \alpha$ and $h_\beta(x) = v$, then $h_\alpha(x) = u$ for some $u \le v$. -/
theorem hardyLike_le_of_ksStep {h : ℕ → ℕ} {A : Set ℕ}
    (hmono : StrictMonoOn h A) (hgt : ∀ a ∈ A, a < h a)
    {α β : Ordinal.{u}} (hα0 : 0 < α) (hβ0 : 0 < β) (hβ : β < Ordinal.epsilon.{u} 0)
    {x v : ℕ} (hstep : Ordinal.KSStep β x α) (hv : hardyLike h A β x = some v) :
    ∃ u ≤ v, hardyLike h A α x = some u :=
  (hardyLike_hierarchy_mutual hmono hgt hβ0 hβ).2.2 α x v hα0 hstep hv

/-- Lemma `lem:h-hierarchy` (4) of Le Houérou–Patey: for $0 < \beta < \varepsilon_0$, if
$h_\beta(x) = v$, then $h(x) \le v$. -/
theorem le_of_hardyLike {h : ℕ → ℕ} {A : Set ℕ} (hgt : ∀ a ∈ A, a < h a)
    {β : Ordinal.{u}} (hβ0 : 0 < β) (hβ : β < Ordinal.epsilon.{u} 0)
    {x v : ℕ} (hv : hardyLike h A β x = some v) :
    h x ≤ v := by
  have hxA : x ∈ A := mem_of_hardyLike_of_pos hβ0 hv
  rw [hardyLike_of_pos_of_mem hβ0 hβ hxA] at hv
  exact hardyLike_self_le hgt hv

end HierarchyProperties

section Composition

private lemma mem_support_cnfCoeff_of_shortCNFBase {γ e : Ordinal.{u}}
    (he : e ∈ (Ordinal.cnfCoeff (Ordinal.shortCNFBase γ)).support) :
    e ∈ (Ordinal.cnfCoeff γ).support := by
  rw [Ordinal.cnfCoeff_shortCNFBase, Finsupp.mem_support_iff, Ordinal.cnfDecAt_apply] at he
  rw [Finsupp.mem_support_iff]
  split_ifs at he <;> omega

private lemma cnfSeparated_omega0_opow_mul_natCast_iff {β δ : Ordinal.{u}}
    {k : ℕ} (hk : k ≠ 0) :
    Ordinal.CNFSeparated β (Ordinal.omega0 ^ δ * (Nat.cast k : Ordinal.{u})) ↔
      β = 0 ∨ ∀ e ∈ (Ordinal.cnfCoeff β).support, δ ≤ e := by
  have hsupp :
      (Ordinal.cnfCoeff (Ordinal.omega0 ^ δ * (Nat.cast k : Ordinal.{u}))).support = {δ} := by
    rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast]
    exact Finsupp.support_single δ hk
  simp [Ordinal.cnfSeparated_def, hk]

private lemma ordPred_lt_of_ne_zero {γ : Ordinal.{u}}
    (hγ0 : γ ≠ 0) (hnlim : ¬ Order.IsSuccLimit γ) :
    Ordinal.ordPred γ < γ := by
  have heq : Ordinal.ordPred γ + 1 = γ := by
    induction hγ : γ using Ordinal.limitRecOn with
    | zero => exact (hγ0 hγ).elim
    | add_one δ _ => rw [Ordinal.ordPred_add_one]
    | limit δ hlim _ => exact (hnlim (hγ ▸ hlim)).elim
  conv_rhs => rw [← heq]
  exact lt_add_one _

private lemma cnfSeparated_ksFundSeq {lam γ : Ordinal.{u}}
    (hγ : γ < Ordinal.epsilon.{u} 0) (hsep : Ordinal.CNFSeparated lam γ) (x : ℕ) :
    Ordinal.CNFSeparated lam (Ordinal.ksFundSeq γ x) := by
  classical
  rcases eq_or_lt_of_le (zero_le (a := γ)) with rfl | hγ0
  · simp
  · rcases eq_or_ne (Ordinal.ksFundSeq γ x) 0 with h0 | hne
    · rw [h0]
      exact Ordinal.cnfSeparated_zero_right lam
    · rcases hsep with rfl | rfl | hsep0
      · exact (hγ0.ne' rfl).elim
      · exact Ordinal.cnfSeparated_zero_left _
      · right; right
        intro e₁ he₁ e₂ he₂
        have he₂_mem_or :
            e₂ ∈ (Ordinal.cnfCoeff γ).support ∨ e₂ ≤ Ordinal.shortCNFExp γ := by
          by_cases hexp0 : Ordinal.shortCNFExp γ = 0
          · left
            rw [Ordinal.ksFundSeq_of_shortCNFExp_eq_zero hγ0 hγ hexp0] at he₂
            exact mem_support_cnfCoeff_of_shortCNFBase he₂
          · have hγ_lt : Ordinal.shortCNFExp γ < γ :=
              Ordinal.shortCNFExp_lt_of_lt_epsilon0 hγ0 hγ
            have hγ_eps : Ordinal.shortCNFExp γ < Ordinal.epsilon.{u} 0 := hγ_lt.trans hγ
            by_cases hlim : Order.IsSuccLimit (Ordinal.shortCNFExp γ)
            · rw [Ordinal.ksFundSeq_of_isSuccLimit_shortCNFExp hγ0 hγ hlim] at he₂
              have hsep_b : Ordinal.CNFSeparated (Ordinal.shortCNFBase γ)
                  (Ordinal.omega0 ^ Ordinal.ksFundSeq (Ordinal.shortCNFExp γ) x) := by
                rw [Ordinal.cnfSeparated_opow_right_iff]
                rcases Ordinal.cnfSeparated_opow_right_iff.mp
                    (Ordinal.cnfSeparated_shortCNF γ) with hb0 | hb
                · exact Or.inl hb0
                · exact Or.inr fun e he ↦
                    (Ordinal.ksFundSeq_lt hlim.pos hγ_eps x).le.trans (hb e he)
              rw [Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_b, Ordinal.cnfCoeff_nadd] at he₂
              rcases Finset.mem_union.mp (Finsupp.support_add he₂) with h1 | h2
              · exact Or.inl (mem_support_cnfCoeff_of_shortCNFBase h1)
              · right
                have h1 : (Ordinal.omega0 ^ Ordinal.ksFundSeq (Ordinal.shortCNFExp γ) x :
                    Ordinal.{u}) =
                    Ordinal.omega0 ^ Ordinal.ksFundSeq (Ordinal.shortCNFExp γ) x *
                      (Nat.cast 1 : Ordinal.{u}) := by simp
                rw [h1, Ordinal.cnfCoeff_omega0_opow_mul_natCast,
                  Finsupp.support_single _ Nat.one_ne_zero, Finset.mem_singleton] at h2
                subst h2
                exact (Ordinal.ksFundSeq_lt hlim.pos hγ_eps x).le
            · rw [Ordinal.ksFundSeq_of_succ_shortCNFExp hγ0 hγ hexp0 hlim] at he₂
              rcases eq_or_ne x 0 with rfl | hx0
              · simp only [Nat.cast_zero, mul_zero, add_zero] at he₂
                exact Or.inl (mem_support_cnfCoeff_of_shortCNFBase he₂)
              · have hsep_b : Ordinal.CNFSeparated (Ordinal.shortCNFBase γ)
                    (Ordinal.omega0 ^ Ordinal.ordPred (Ordinal.shortCNFExp γ) *
                      (Nat.cast x : Ordinal.{u})) := by
                  rw [cnfSeparated_omega0_opow_mul_natCast_iff hx0]
                  rcases Ordinal.cnfSeparated_opow_right_iff.mp
                      (Ordinal.cnfSeparated_shortCNF γ) with hb0 | hb'
                  · exact Or.inl hb0
                  · exact Or.inr fun a ha ↦ (ordPred_lt_of_ne_zero hexp0 hlim).le.trans (hb' a ha)
                rw [Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_b, Ordinal.cnfCoeff_nadd] at he₂
                rcases Finset.mem_union.mp (Finsupp.support_add he₂) with h1 | h2
                · exact Or.inl (mem_support_cnfCoeff_of_shortCNFBase h1)
                · right
                  rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hx0,
                    Finset.mem_singleton] at h2
                  subst h2
                  exact (ordPred_lt_of_ne_zero hexp0 hlim).le
        rcases he₂_mem_or with hmem | hle
        · exact hsep0 e₁ he₁ e₂ hmem
        · exact hle.trans
            (hsep0 e₁ he₁ (Ordinal.shortCNFExp γ) (Ordinal.shortCNFExp_mem_support hγ0))

/-- Lemma `lem:h-composition` of Le Houérou–Patey: if $\beta \gg \alpha$ below $\varepsilon_0$
and $h_{\beta + \alpha}(x) = z$, then $h_\alpha(x) = y$ and $h_\beta(y) = z$ for some
$y \in \mathbb{N}$. -/
theorem hardyLike_add_of_cnfSeparated {h : ℕ → ℕ} {A : Set ℕ}
    {α β : Ordinal.{u}} (hα : α < Ordinal.epsilon.{u} 0) (hβ : β < Ordinal.epsilon.{u} 0)
    (hsep : Ordinal.CNFSeparated β α) {x z : ℕ}
    (hz : hardyLike h A (β + α) x = some z) :
    ∃ y : ℕ, hardyLike h A α x = some y ∧ hardyLike h A β y = some z := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hα0
    · rw [add_zero] at hz
      exact ⟨x, hardyLike_zero h A x, hz⟩
    · have hsum_pos : 0 < β + α := add_pos_of_nonneg_of_pos (zero_le (a := β)) hα0
      have hsum_eps : β + α < Ordinal.epsilon.{u} 0 := Ordinal.add_lt_epsilon0 hβ hα
      have hxA : x ∈ A := mem_of_hardyLike_of_pos hsum_pos hz
      rw [hardyLike_of_pos_of_mem hsum_pos hsum_eps hxA,
        Ordinal.ksFundSeq_of_cnfSeparated hβ hα hsep hα0 x] at hz
      have hlt : Ordinal.ksFundSeq α x < α := Ordinal.ksFundSeq_lt hα0 hα x
      have hlt_eps : Ordinal.ksFundSeq α x < Ordinal.epsilon.{u} 0 := hlt.trans hα
      obtain ⟨y, hy1, hy2⟩ :=
        ih (Ordinal.ksFundSeq α x) hlt hlt_eps (cnfSeparated_ksFundSeq hα hsep x) hz
      refine ⟨y, ?_, hy2⟩
      rw [hardyLike_of_pos_of_mem hα0 hα hxA]
      exact hy1

/-- Equivalence form of `hardyLike_add_of_cnfSeparated`: for $\beta \gg \alpha$ below
$\varepsilon_0$, $h_{\beta + \alpha}(x) = z$ if and only if there exists $y \in \mathbb{N}$ such
that $h_\alpha(x) = y$ and $h_\beta(y) = z$. -/
theorem hardyLike_add_of_cnfSeparated_iff {h : ℕ → ℕ} {A : Set ℕ}
    {α β : Ordinal.{u}} (hα : α < Ordinal.epsilon.{u} 0) (hβ : β < Ordinal.epsilon.{u} 0)
    (hsep : Ordinal.CNFSeparated β α) (x z : ℕ) :
    hardyLike h A (β + α) x = some z ↔
      ∃ y : ℕ, hardyLike h A α x = some y ∧ hardyLike h A β y = some z := by
  refine ⟨hardyLike_add_of_cnfSeparated hα hβ hsep, ?_⟩
  rintro ⟨y, hy, hz⟩
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rcases eq_or_lt_of_le (zero_le (a := α)) with rfl | hα0
    · rw [hardyLike_zero, Option.some.injEq] at hy
      subst hy
      rwa [add_zero]
    · have hxA : x ∈ A := mem_of_hardyLike_of_pos hα0 hy
      rw [hardyLike_of_pos_of_mem hα0 hα hxA] at hy
      have hsum_pos : 0 < β + α := add_pos_of_nonneg_of_pos (zero_le (a := β)) hα0
      have hsum_eps : β + α < Ordinal.epsilon.{u} 0 := Ordinal.add_lt_epsilon0 hβ hα
      have hlt : Ordinal.ksFundSeq α x < α := Ordinal.ksFundSeq_lt hα0 hα x
      have hlt_eps : Ordinal.ksFundSeq α x < Ordinal.epsilon.{u} 0 := hlt.trans hα
      rw [hardyLike_of_pos_of_mem hsum_pos hsum_eps hxA,
        Ordinal.ksFundSeq_of_cnfSeparated hβ hα hsep hα0 x]
      exact ih (Ordinal.ksFundSeq α x) hlt hlt_eps (cnfSeparated_ksFundSeq hα hsep x)
        (x := h x) hy

end Composition

end Papers.arxiv_2602_08778
