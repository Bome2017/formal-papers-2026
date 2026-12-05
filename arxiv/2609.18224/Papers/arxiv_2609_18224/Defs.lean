module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florin Nichita, "Remembering Solomon
   Marcus", arXiv:2609.18224 (v1), https://arxiv.org/abs/2609.18224v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quandle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.WithBot

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Core Definitions for Remembering Solomon Marcus (`arXiv:2609.18224v1`)

This module defines the real-analytic operations, generalized logarithms/radicals, weak racks,
rack and weak-rack trigonometric/exponential/hyperbolic maps, and the set-theoretic Quantum
Yang--Baxter operator from Florin Nichita, *Remembering Solomon Marcus* (`arXiv:2609.18224v1`),
together with same-file `@[simp]` and unfolding API lemmas.

## Main declarations

- `Papers.arxiv_2609_18224.univLog2`, `Papers.arxiv_2609_18224.univLog3`,
  `Papers.arxiv_2609_18224.genRad2`, `Papers.arxiv_2609_18224.logAdd`,
  `Papers.arxiv_2609_18224.tropDeformAdd`, `Papers.arxiv_2609_18224.withBotTropDeformAdd`,
  `Papers.arxiv_2609_18224.symmPow`, `Papers.arxiv_2609_18224.logEulerPair`.
- `Papers.arxiv_2609_18224.WeakRack`, `Papers.arxiv_2609_18224.Rack.toWeakRack`.
- `Papers.arxiv_2609_18224.rackPi`, `Papers.arxiv_2609_18224.rackU`,
  `Papers.arxiv_2609_18224.rackCos`, `Papers.arxiv_2609_18224.rackSin`,
  `Papers.arxiv_2609_18224.rackExp`, `Papers.arxiv_2609_18224.rackCosh`,
  `Papers.arxiv_2609_18224.rackSinh`, `Papers.arxiv_2609_18224.diagMap`,
  `Papers.arxiv_2609_18224.prodDualAct`.
- `Papers.arxiv_2609_18224.weakRackPi`, `Papers.arxiv_2609_18224.weakRackU`,
  `Papers.arxiv_2609_18224.weakRackCos`, `Papers.arxiv_2609_18224.weakRackSin`,
  `Papers.arxiv_2609_18224.weakRackExp`, `Papers.arxiv_2609_18224.weakRackCosh`,
  `Papers.arxiv_2609_18224.weakRackSinh`.
- `Papers.arxiv_2609_18224.qybe12`, `Papers.arxiv_2609_18224.qybe13`,
  `Papers.arxiv_2609_18224.qybe23`, `Papers.arxiv_2609_18224.IsSetTheoreticQYBE`.

## Source correspondence

- `SM5final5bis11.tex` Section 2.1: `univLog2`, `univLog3`, `genRad2`.
- `SM5final5bis11.tex` Section 2.2: `logAdd`, `tropDeformAdd`, `symmPow`.
- `SM5final5bis11.tex` Section 2.4: `withBotTropDeformAdd`, `logEulerPair`.
- `SM5final5bis11.tex` Section 4.1: `rackPi`, `rackU`, `rackCos`, `rackSin`.
- `SM5final5bis11.tex` Section 4.2: `WeakRack`, `Rack.toWeakRack`, `weakRackPi`, `weakRackU`,
  `weakRackCos`, `weakRackSin`.
- `SM5final5bis11.tex` Section 4.3: `diagMap`, `prodDualAct`, `rackExp`, `weakRackExp`,
  `rackCosh`, `rackSinh`, `weakRackCosh`, `weakRackSinh`, `qybe12`, `qybe13`, `qybe23`,
  `IsSetTheoreticQYBE`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for theorem-level domain
restrictions documented in downstream modules.
-/

public section

namespace Papers.arxiv_2609_18224

open scoped Quandles

/-! ### Real Operations, Logarithms, and Radicals (Section 2) -/

private lemma strictMonoOn_self_rpow : StrictMonoOn (fun m : ℝ ↦ m ^ m) (Set.Ici (1 : ℝ)) := by
  intro a ha b hb hab
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : (0 : ℝ) < b := lt_of_lt_of_le zero_lt_one hb
  calc
    a ^ a < b ^ a := Real.rpow_lt_rpow (le_of_lt ha0) hab ha0
    _ ≤ b ^ b := Real.rpow_le_rpow_of_exponent_le hb (le_of_lt hab)

private lemma existsUnique_self_rpow {x : ℝ} (hx : 1 ≤ x) :
    ∃! m : ℝ, 1 ≤ m ∧ m ^ m = x := by
  have hcont : ContinuousOn (fun m : ℝ ↦ m ^ m) (Set.Icc 1 x) := by
    intro m hm
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
    exact (continuousAt_id.rpow continuousAt_id (Or.inl (ne_of_gt hm0))).continuousWithinAt
  have h1 : (1 : ℝ) ^ (1 : ℝ) ≤ x := by simpa using hx
  have hx_le : x ≤ x ^ x := by
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ x := Real.rpow_le_rpow_of_exponent_le hx hx
  obtain ⟨m, hmIcc, hmeq⟩ := intermediate_value_Icc hx hcont ⟨h1, hx_le⟩
  refine ⟨m, ⟨hmIcc.1, hmeq⟩, ?_⟩
  intro y hy
  exact strictMonoOn_self_rpow.injOn hy.1 hmIcc.1 (hy.2.trans hmeq.symm)

/-- Universal logarithm of order two $L_2(x)$: for $x \ge 1$, the unique $m \ge 1$ (equivalently
the largest $m > 0$) satisfying $m^m = x$. -/
noncomputable def univLog2 (x : ℝ) : ℝ :=
  if hx : 1 ≤ x then Classical.choose (existsUnique_self_rpow hx) else 0

/-- For $x \ge 1$, $1 \le L_2(x)$ and $L_2(x)^{L_2(x)} = x$. -/
theorem univLog2_spec {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ univLog2 x ∧ (univLog2 x) ^ (univLog2 x) = x := by
  unfold univLog2
  split_ifs
  exact (Classical.choose_spec (existsUnique_self_rpow hx)).1

/-- For $x \ge 1$, $L_2(x)^{L_2(x)} = x$. -/
@[simp]
theorem univLog2_rpow_self {x : ℝ} (hx : 1 ≤ x) :
    (univLog2 x) ^ (univLog2 x) = x :=
  (univLog2_spec hx).2

/-- For $x \ge 1$, $1 \le L_2(x)$. -/
theorem one_le_univLog2 {x : ℝ} (hx : 1 ≤ x) : 1 ≤ univLog2 x :=
  (univLog2_spec hx).1

/-- For $x \ge 1$, any $m \ge 1$ with $m^m = x$ equals $L_2(x)$. -/
theorem univLog2_eq_of_rpow_eq {x m : ℝ} (hx : 1 ≤ x) (hm1 : 1 ≤ m) (hmeq : m ^ m = x) :
    univLog2 x = m := by
  unfold univLog2
  split_ifs
  exact ((Classical.choose_spec (existsUnique_self_rpow hx)).2 m ⟨hm1, hmeq⟩).symm

/-- Universal logarithm of $m^m$ equals $m$ for $m \ge 1$. -/
@[simp]
theorem univLog2_self_rpow {m : ℝ} (hm : 1 ≤ m) :
    univLog2 (m ^ m) = m := by
  have hx : 1 ≤ m ^ m := Real.one_le_rpow hm (le_trans zero_le_one hm)
  exact univLog2_eq_of_rpow_eq hx hm rfl

/-- Monotonicity equivalence $L_2(x) \le y \iff x \le y^y$ for $x, y \ge 1$. -/
theorem univLog2_le_iff {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    univLog2 x ≤ y ↔ x ≤ y ^ y := by
  constructor
  · intro hle
    calc
      x = (univLog2 x) ^ (univLog2 x) := (univLog2_rpow_self hx).symm
      _ ≤ y ^ y := strictMonoOn_self_rpow.monotoneOn (one_le_univLog2 hx) hy hle
  · intro hle
    by_contra! hlt
    have hgt : y ^ y < (univLog2 x) ^ (univLog2 x) :=
      strictMonoOn_self_rpow hy (one_le_univLog2 hx) hlt
    rw [univLog2_rpow_self hx] at hgt
    exact not_lt_of_ge hle hgt

/-- For $x \ge 1$, $L_2(x)$ is the largest real $m$ satisfying $m^m = x$. -/
theorem le_univLog2_of_rpow_eq {x m : ℝ} (hx : 1 ≤ x) (hmeq : m ^ m = x) :
    m ≤ univLog2 x := by
  by_cases hm1 : 1 ≤ m
  · exact le_of_eq (univLog2_eq_of_rpow_eq hx hm1 hmeq).symm
  · push Not at hm1
    exact le_trans (le_of_lt hm1) (one_le_univLog2 hx)

private lemma strictMonoOn_tetration3 :
    StrictMonoOn (fun m : ℝ ↦ m ^ (m ^ m)) (Set.Ici (1 : ℝ)) := by
  intro a ha b hb hab
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le zero_lt_one ha
  have haa : 1 ≤ a ^ a := Real.one_le_rpow ha (le_of_lt ha0)
  have hpow : a ^ a < b ^ b := strictMonoOn_self_rpow ha hb hab
  calc
    a ^ (a ^ a) < b ^ (a ^ a) :=
      Real.rpow_lt_rpow (le_of_lt ha0) hab (lt_of_lt_of_le zero_lt_one haa)
    _ ≤ b ^ (b ^ b) :=
      Real.rpow_le_rpow_of_exponent_le hb (le_of_lt hpow)

private lemma existsUnique_tetration3 {x : ℝ} (hx : 1 ≤ x) :
    ∃! m : ℝ, 1 ≤ m ∧ m ^ (m ^ m) = x := by
  have hcont : ContinuousOn (fun m : ℝ ↦ m ^ (m ^ m)) (Set.Icc 1 x) := by
    intro m hm
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm.1
    have hinner : ContinuousAt (fun t : ℝ ↦ t ^ t) m :=
      continuousAt_id.rpow continuousAt_id (Or.inl (ne_of_gt hm0))
    exact (continuousAt_id.rpow hinner (Or.inl (ne_of_gt hm0))).continuousWithinAt
  have h1 : (1 : ℝ) ^ ((1 : ℝ) ^ (1 : ℝ)) ≤ x := by simpa using hx
  have hx_le : x ≤ x ^ (x ^ x) := by
    have hxx : 1 ≤ x ^ x := Real.one_le_rpow hx (le_trans zero_le_one hx)
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (x ^ x) := Real.rpow_le_rpow_of_exponent_le hx hxx
  obtain ⟨m, hmIcc, hmeq⟩ := intermediate_value_Icc hx hcont ⟨h1, hx_le⟩
  refine ⟨m, ⟨hmIcc.1, hmeq⟩, ?_⟩
  intro y hy
  exact strictMonoOn_tetration3.injOn hy.1 hmIcc.1 (hy.2.trans hmeq.symm)

/-- Universal logarithm of order three $L_3(x)$: for $x \ge 1$, the unique $m \ge 1$
satisfying $m^{m^m} = x$. -/
noncomputable def univLog3 (x : ℝ) : ℝ :=
  if hx : 1 ≤ x then Classical.choose (existsUnique_tetration3 hx) else 0

/-- For $x \ge 1$, $1 \le L_3(x)$ and $L_3(x)^{L_3(x)^{L_3(x)}} = x$. -/
theorem univLog3_spec {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ univLog3 x ∧ (univLog3 x) ^ ((univLog3 x) ^ (univLog3 x)) = x := by
  unfold univLog3
  split_ifs
  exact (Classical.choose_spec (existsUnique_tetration3 hx)).1

/-- For $x \ge 1$, any $m \ge 1$ with $m^{m^m} = x$ equals $L_3(x)$. -/
theorem univLog3_eq_of_rpow_eq {x m : ℝ} (hx : 1 ≤ x) (hm1 : 1 ≤ m)
    (hmeq : m ^ (m ^ m) = x) : univLog3 x = m := by
  unfold univLog3
  split_ifs
  exact ((Classical.choose_spec (existsUnique_tetration3 hx)).2 m ⟨hm1, hmeq⟩).symm

/-- Generalized radical $R_2(x) = \sqrt{2}^{\sqrt{\log_{\sqrt{2}} x}}$. -/
noncomputable def genRad2 (x : ℝ) : ℝ :=
  (Real.sqrt 2) ^ (Real.sqrt (Real.logb (Real.sqrt 2) x))

/-- Unfolding lemma for `genRad2`. -/
theorem genRad2_def (x : ℝ) :
    genRad2 x = (Real.sqrt 2) ^ (Real.sqrt (Real.logb (Real.sqrt 2) x)) := by
  unfold genRad2; rfl

/-- Logarithmic addition $a \circ b = \log_{\sqrt{2}}(\sqrt{2}^a + \sqrt{2}^b)$. -/
noncomputable def logAdd (a b : ℝ) : ℝ :=
  Real.logb (Real.sqrt 2) ((Real.sqrt 2) ^ a + (Real.sqrt 2) ^ b)

/-- Unfolding lemma for `logAdd`. -/
theorem logAdd_def (a b : ℝ) :
    logAdd a b = Real.logb (Real.sqrt 2) ((Real.sqrt 2) ^ a + (Real.sqrt 2) ^ b) := by
  unfold logAdd; rfl

/-- Tropical-like deformed addition: $a \oplus a = a + 2$ and $a \oplus b = \max(a, b) + 1$ for
$a \ne b$. -/
noncomputable def tropDeformAdd (a b : ℝ) : ℝ :=
  if a = b then a + 2 else max a b + 1

/-- Evaluation of `tropDeformAdd` on identical arguments. -/
@[simp]
theorem tropDeformAdd_self (a : ℝ) : tropDeformAdd a a = a + 2 := by
  unfold tropDeformAdd
  split_ifs <;> simp_all

/-- Evaluation of `tropDeformAdd` on distinct arguments. -/
theorem tropDeformAdd_of_ne {a b : ℝ} (hab : a ≠ b) :
    tropDeformAdd a b = max a b + 1 := by
  unfold tropDeformAdd
  split_ifs <;> simp_all

/-- Extension of `tropDeformAdd` to $\mathbb{R} \cup \{-\infty\}$ (`WithBot ℝ`), with $\bot$
($-\infty$) as two-sided neutral element. -/
noncomputable def withBotTropDeformAdd : WithBot ℝ → WithBot ℝ → WithBot ℝ
  | ⊥, y => y
  | x, ⊥ => x
  | (a : ℝ), (b : ℝ) => (tropDeformAdd a b : ℝ)

/-- Left neutrality of $\bot$ (`-∞`) for `withBotTropDeformAdd`. -/
@[simp]
theorem bot_withBotTropDeformAdd (y : WithBot ℝ) :
    withBotTropDeformAdd ⊥ y = y := by
  unfold withBotTropDeformAdd; rfl

/-- Right neutrality of $\bot$ (`-∞`) for `withBotTropDeformAdd`. -/
@[simp]
theorem withBotTropDeformAdd_bot (x : WithBot ℝ) :
    withBotTropDeformAdd x ⊥ = x := by
  cases x <;> unfold withBotTropDeformAdd <;> rfl

/-- Evaluation of `withBotTropDeformAdd` on finite reals. -/
@[simp]
theorem coe_withBotTropDeformAdd (a b : ℝ) :
    withBotTropDeformAdd (a : WithBot ℝ) (b : WithBot ℝ) = (tropDeformAdd a b : ℝ) := by
  unfold withBotTropDeformAdd; rfl

/-- Symmetric exponentiation $\widehat{a^b} = \sqrt{2}^{(\log_{\sqrt{2}} a)(\log_{\sqrt{2}} b)}$. -/
noncomputable def symmPow (a b : ℝ) : ℝ :=
  (Real.sqrt 2) ^ (Real.logb (Real.sqrt 2) a * Real.logb (Real.sqrt 2) b)

/-- Unfolding lemma for `symmPow`. -/
theorem symmPow_def (a b : ℝ) :
    symmPow a b = (Real.sqrt 2) ^ (Real.logb (Real.sqrt 2) a * Real.logb (Real.sqrt 2) b) := by
  unfold symmPow; rfl

/-- Logarithmic Euler pair at $(-\infty, t)$:
$[\log_2(\cos^2(\sqrt{2}^t)), \log_2(\sin^2(\sqrt{2}^t))]$. -/
noncomputable def logEulerPair (t : ℝ) : ℝ × ℝ :=
  (Real.logb 2 ((Real.cos ((Real.sqrt 2) ^ t)) ^ 2),
   Real.logb 2 ((Real.sin ((Real.sqrt 2) ^ t)) ^ 2))

/-- Unfolding lemma for `logEulerPair`. -/
theorem logEulerPair_def (t : ℝ) :
    logEulerPair t =
      (Real.logb 2 ((Real.cos ((Real.sqrt 2) ^ t)) ^ 2),
       Real.logb 2 ((Real.sin ((Real.sqrt 2) ^ t)) ^ 2)) := by
  unfold logEulerPair; rfl

/-! ### Weak Racks and Rack / Weak-Rack Trigonometry (Section 4) -/

/-- A weak rack $(S, \cdot, \diamond)$ (with $a \cdot b = a \triangleleft b$ and
$b \diamond a = a \triangleleft^{-1} b$) satisfying left self-distributivity of $\triangleleft$,
right self-distributivity of $\diamond$, and $(a \cdot b) \diamond a = a \cdot (b \diamond a)$. -/
class WeakRack (α : Type*) extends Shelf α where
  /-- Second binary operation $a \triangleleft^{-1} b$ (written $b \diamond a$ in the source). -/
  invAct : α → α → α
  /-- Compatibility $(a \cdot b) \diamond a = a \cdot (b \diamond a)$. -/
  invAct_act_comm : ∀ x y : α, invAct x (act x y) = act x (invAct x y)
  /-- Right self-distributivity
  $(c \diamond b) \diamond a = (c \diamond a) \diamond (b \diamond a)$. -/
  self_distrib_inv : ∀ {x y z : α},
    invAct x (invAct y z) = invAct (invAct x y) (invAct x z)

/-- Every rack is canonically a weak rack. -/
instance (priority := 100) Rack.toWeakRack (R : Type*) [Rack R] : WeakRack R where
  invAct := Rack.invAct
  invAct_act_comm x y := by rw [Rack.invAct_act_eq, Rack.act_invAct_eq]
  self_distrib_inv := Rack.self_distrib_inv

/-- Element $\Pi = e \cdot O$ in a shelf/rack. -/
def rackPi {S : Type*} [Shelf S] (e O : S) : S := e ◃ O

/-- Unfolding lemma for `rackPi`. -/
theorem rackPi_def {S : Type*} [Shelf S] (e O : S) : rackPi e O = e ◃ O := by
  unfold rackPi; rfl

/-- Element $U = e \cdot (e \cdot O)$ in a shelf/rack. -/
def rackU {S : Type*} [Shelf S] (e O : S) : S := e ◃ (e ◃ O)

/-- Unfolding lemma for `rackU`. -/
theorem rackU_def {S : Type*} [Shelf S] (e O : S) : rackU e O = e ◃ (e ◃ O) := by
  unfold rackU; rfl

/-- Rack cosine $\cos x = e \cdot x$. -/
def rackCos {S : Type*} [Rack S] (e x : S) : S := e ◃ x

/-- Evaluation lemma for `rackCos`. -/
@[simp]
theorem rackCos_apply {S : Type*} [Rack S] (e x : S) : rackCos e x = e ◃ x := by
  unfold rackCos; rfl

/-- Rack sine $\sin x = x \diamond e = e \triangleleft^{-1} x$. -/
def rackSin {S : Type*} [Rack S] (e x : S) : S := e ◃⁻¹ x

/-- Evaluation lemma for `rackSin`. -/
@[simp]
theorem rackSin_apply {S : Type*} [Rack S] (e x : S) : rackSin e x = e ◃⁻¹ x := by
  unfold rackSin; rfl

/-- Weak-rack cosine $\cos x = e \cdot x$. -/
def weakRackCos {S : Type*} [WeakRack S] (e x : S) : S := e ◃ x

/-- Evaluation lemma for `weakRackCos`. -/
@[simp]
theorem weakRackCos_apply {S : Type*} [WeakRack S] (e x : S) : weakRackCos e x = e ◃ x := by
  unfold weakRackCos; rfl

/-- Weak-rack sine $\sin x = x \diamond e = \mathrm{invAct}\, e\, x$. -/
def weakRackSin {S : Type*} [WeakRack S] (e x : S) : S := WeakRack.invAct e x

/-- Evaluation lemma for `weakRackSin`. -/
@[simp]
theorem weakRackSin_apply {S : Type*} [WeakRack S] (e x : S) :
    weakRackSin e x = WeakRack.invAct e x := by
  unfold weakRackSin; rfl

/-- Diagonal map $\Delta : S \to S \times S$, $x \mapsto (x, x)$. -/
def diagMap {S : Type*} (x : S) : S × S := (x, x)

/-- Evaluation lemma for `diagMap`. -/
@[simp]
theorem diagMap_apply {S : Type*} (x : S) : diagMap x = (x, x) := by
  unfold diagMap; rfl

/-- Main product operation $(x, y) \square (u, v) = (x \cdot u, v \diamond y) = (x \triangleleft u,
y \triangleleft^{-1} v)$ on $S \times S$ induced by a rack and its dual. -/
def prodDualAct {S : Type*} [Rack S] (p q : S × S) : S × S :=
  (p.1 ◃ q.1, p.2 ◃⁻¹ q.2)

/-- Evaluation lemma for `prodDualAct`. -/
@[simp]
theorem prodDualAct_apply {S : Type*} [Rack S] (x y u v : S) :
    prodDualAct (x, y) (u, v) = (x ◃ u, y ◃⁻¹ v) := by
  unfold prodDualAct; rfl

/-- Rack exponential map $\exp_a(x, y) = (a \cdot x, a * y) =
(a \triangleleft x, a \triangleleft^{-1} y)$. -/
def rackExp {S : Type*} [Rack S] (a : S) (p : S × S) : S × S :=
  (a ◃ p.1, a ◃⁻¹ p.2)

/-- Evaluation lemma for `rackExp`. -/
@[simp]
theorem rackExp_apply {S : Type*} [Rack S] (a x y : S) :
    rackExp a (x, y) = (a ◃ x, a ◃⁻¹ y) := by
  unfold rackExp; rfl

/-- Weak-rack exponential map $\exp_a(x, y) = (a \cdot x, a * y)$. -/
def weakRackExp {S : Type*} [WeakRack S] (a : S) (p : S × S) : S × S :=
  (a ◃ p.1, WeakRack.invAct a p.2)

/-- Evaluation lemma for `weakRackExp`. -/
@[simp]
theorem weakRackExp_apply {S : Type*} [WeakRack S] (a x y : S) :
    weakRackExp a (x, y) = (a ◃ x, WeakRack.invAct a y) := by
  unfold weakRackExp; rfl

/-- Rack hyperbolic cosine $\cosh(x, y) = (e \cdot x, y)$. -/
def rackCosh {S : Type*} [Rack S] (e : S) (p : S × S) : S × S :=
  (e ◃ p.1, p.2)

/-- Evaluation lemma for `rackCosh`. -/
@[simp]
theorem rackCosh_apply {S : Type*} [Rack S] (e x y : S) :
    rackCosh e (x, y) = (e ◃ x, y) := by
  unfold rackCosh; rfl

/-- Rack hyperbolic sine $\sinh(x, y) = (x, e * y) = (x, e \triangleleft^{-1} y)$. -/
def rackSinh {S : Type*} [Rack S] (e : S) (p : S × S) : S × S :=
  (p.1, e ◃⁻¹ p.2)

/-- Evaluation lemma for `rackSinh`. -/
@[simp]
theorem rackSinh_apply {S : Type*} [Rack S] (e x y : S) :
    rackSinh e (x, y) = (x, e ◃⁻¹ y) := by
  unfold rackSinh; rfl

/-- Weak-rack hyperbolic cosine $\cosh(x, y) = (e \cdot x, y)$. -/
def weakRackCosh {S : Type*} [WeakRack S] (e : S) (p : S × S) : S × S :=
  (e ◃ p.1, p.2)

/-- Evaluation lemma for `weakRackCosh`. -/
@[simp]
theorem weakRackCosh_apply {S : Type*} [WeakRack S] (e x y : S) :
    weakRackCosh e (x, y) = (e ◃ x, y) := by
  unfold weakRackCosh; rfl

/-- Weak-rack hyperbolic sine $\sinh(x, y) = (x, e * y)$. -/
def weakRackSinh {S : Type*} [WeakRack S] (e : S) (p : S × S) : S × S :=
  (p.1, WeakRack.invAct e p.2)

/-- Evaluation lemma for `weakRackSinh`. -/
@[simp]
theorem weakRackSinh_apply {S : Type*} [WeakRack S] (e x y : S) :
    weakRackSinh e (x, y) = (x, WeakRack.invAct e y) := by
  unfold weakRackSinh; rfl

/-! ### Set-Theoretic Quantum Yang--Baxter Equation (Section 4.3) -/

/-- Action of $R : X \times X \to X \times X$ on the first two factors of $X \times X \times X$. -/
def qybe12 {X : Type*} (R : X × X → X × X) (t : X × X × X) : X × X × X :=
  ((R (t.1, t.2.1)).1, (R (t.1, t.2.1)).2, t.2.2)

/-- Evaluation lemma for `qybe12`. -/
@[simp]
theorem qybe12_apply {X : Type*} (R : X × X → X × X) (x y z : X) :
    qybe12 R (x, y, z) = ((R (x, y)).1, (R (x, y)).2, z) := by
  unfold qybe12; rfl

/-- Action of $R : X \times X \to X \times X$ on the first and third factors of
$X \times X \times X$. -/
def qybe13 {X : Type*} (R : X × X → X × X) (t : X × X × X) : X × X × X :=
  ((R (t.1, t.2.2)).1, t.2.1, (R (t.1, t.2.2)).2)

/-- Evaluation lemma for `qybe13`. -/
@[simp]
theorem qybe13_apply {X : Type*} (R : X × X → X × X) (x y z : X) :
    qybe13 R (x, y, z) = ((R (x, z)).1, y, (R (x, z)).2) := by
  unfold qybe13; rfl

/-- Action of $R : X \times X \to X \times X$ on the second and third factors of
$X \times X \times X$. -/
def qybe23 {X : Type*} (R : X × X → X × X) (t : X × X × X) : X × X × X :=
  (t.1, (R (t.2.1, t.2.2)).1, (R (t.2.1, t.2.2)).2)

/-- Evaluation lemma for `qybe23`. -/
@[simp]
theorem qybe23_apply {X : Type*} (R : X × X → X × X) (x y z : X) :
    qybe23 R (x, y, z) = (x, (R (y, z)).1, (R (y, z)).2) := by
  unfold qybe23; rfl

/-- Predicate that $R : X \times X \to X \times X$ satisfies the set-theoretic Quantum
Yang--Baxter equation $R^{12} \circ R^{13} \circ R^{23} = R^{23} \circ R^{13} \circ R^{12}$. -/
def IsSetTheoreticQYBE {X : Type*} (R : X × X → X × X) : Prop :=
  qybe12 R ∘ qybe13 R ∘ qybe23 R = qybe23 R ∘ qybe13 R ∘ qybe12 R

/-- Unfolding lemma for `IsSetTheoreticQYBE`. -/
theorem isSetTheoreticQYBE_def {X : Type*} (R : X × X → X × X) :
    IsSetTheoreticQYBE R =
      (qybe12 R ∘ qybe13 R ∘ qybe23 R = qybe23 R ∘ qybe13 R ∘ qybe12 R) := by
  unfold IsSetTheoreticQYBE; rfl

end Papers.arxiv_2609_18224
