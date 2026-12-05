module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Pollaci, "Fixpoint Semantics for
   DatalogMTL with Negation", EPTCS 439, 2026, pp. 263-277, arXiv:2601.03841,
   https://arxiv.org/abs/2601.03841v1 (doi:10.4204/EPTCS.439.19). Original paper copyright (c)
   2026 S. Pollaci, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2601_03841.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Metric Interval Constructors and Syntactic Lemmas for DatalogMTL$^\neg$ (`arXiv:2601.03841`)

Develops the metric interval constructors and substitution, variable, and grounding lemmas for
Samuele Pollaci, *Fixpoint Semantics for DatalogMTL with Negation* (EPTCS 439, 2026, pp. 263–277;
`arXiv:2601.03841`, Section 2.2), building on `Papers.arxiv_2601_03841.Defs`:

1. **Metric interval constructors (`MetricInterval`, `NonnegMetricInterval`)**:
   - Closed bounded intervals $[a, b]$ (`MetricInterval.Icc`), point intervals $[t, t]$
     (`MetricInterval.singleton`), half-infinite closed rays $[a, +\infty)$ and $(-\infty, b]$
     (`MetricInterval.Ici`, `MetricInterval.Iic`), the full timeline $(-\infty, +\infty)$
     (`MetricInterval.univ`), bounded open/half-open intervals $[a, b)$, $(a, b]$, $(a, b)$
     (`MetricInterval.Ico`, `MetricInterval.Ioc`, `MetricInterval.Ioo`), open unbounded rays
     $(a, +\infty)$ and $(-\infty, b)$ (`MetricInterval.Ioi`, `MetricInterval.Iio`), non-negative
     sub-interval constructors, and the irrational Dedekind-cut counterexample
     `NonnegMetricInterval.not_exists_isLUB_rat_sqrt_two`.
2. **Substitution, variable, and grounding properties (`RelAtom`, `MetricAtom`, `HeadAtom`,
   `Rule`)**:
   - Functoriality (`map_comp`), injectivity preservation (`map_injective`),
     variable-restriction extensionality (`map_congr_vars`), inclusion of safe variables
     (`MetricAtom.safeVars_subset_vars`), and grounding characterizations
     (`Rule.isGroundingOf_map_inl`, `Rule.isGroundingOf_iff_exists_total`).
-/

public section

namespace Papers.arxiv_2601_03841

namespace MetricInterval

variable {T : Type*} [LinearOrder T]

private lemma isGLB_withBot_some_of_mem {s : Set T} {a : T} (ha : a ∈ s)
    (hlb : ∀ t ∈ s, a ≤ t) : IsGLB (WithBot.some '' s) (WithBot.some a) :=
  ⟨by rintro _ ⟨t, ht, rfl⟩; exact WithBot.coe_le_coe.mpr (hlb t ht), fun _ hc ↦ hc ⟨a, ha, rfl⟩⟩

private lemma isLUB_withTop_some_of_mem {s : Set T} {b : T} (hb : b ∈ s)
    (hub : ∀ t ∈ s, t ≤ b) : IsLUB (WithTop.some '' s) (WithTop.some b) :=
  ⟨by rintro _ ⟨t, ht, rfl⟩; exact WithTop.coe_le_coe.mpr (hub t ht), fun _ hc ↦ hc ⟨b, hb, rfl⟩⟩

private lemma isGLB_withBot_some_of_dense {s : Set T} {a : T}
    (hlb : ∀ t ∈ s, a ≤ t) (hdense : ∀ x : T, a < x → ∃ m ∈ s, m < x) :
    IsGLB (WithBot.some '' s) (WithBot.some a) := by
  refine ⟨by rintro _ ⟨t, ht, rfl⟩; exact WithBot.coe_le_coe.mpr (hlb t ht), fun c hc ↦ ?_⟩
  cases c with
  | bot => exact bot_le
  | coe x =>
    apply WithBot.coe_le_coe.mpr
    by_contra hax
    obtain ⟨m, hm_mem, hmx⟩ := hdense x (lt_of_not_ge hax)
    exact hmx.not_ge (WithBot.coe_le_coe.mp (hc ⟨m, hm_mem, rfl⟩))

private lemma isLUB_withTop_some_of_dense {s : Set T} {b : T}
    (hub : ∀ t ∈ s, t ≤ b) (hdense : ∀ x : T, x < b → ∃ m ∈ s, x < m) :
    IsLUB (WithTop.some '' s) (WithTop.some b) := by
  refine ⟨by rintro _ ⟨t, ht, rfl⟩; exact WithTop.coe_le_coe.mpr (hub t ht), fun c hc ↦ ?_⟩
  cases c with
  | top => exact le_top
  | coe x =>
    apply WithTop.coe_le_coe.mpr
    by_contra hxb
    obtain ⟨m, hm_mem, hxm⟩ := hdense x (lt_of_not_ge hxb)
    exact hxm.not_ge (WithTop.coe_le_coe.mp (hc ⟨m, hm_mem, rfl⟩))

private lemma isGLB_withBot_some_of_lt_dense [DenselyOrdered T] {s : Set T} {a b : T}
    (hab : a < b) (hlb : ∀ t ∈ s, a ≤ t) (hmem : ∀ m : T, a < m → m < b → m ∈ s) :
    IsGLB (WithBot.some '' s) (WithBot.some a) :=
  isGLB_withBot_some_of_dense hlb fun x hxa ↦ by
    obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min hxa hab)
    exact ⟨m, hmem m hm1 (hm2.trans_le (min_le_right x b)), hm2.trans_le (min_le_left x b)⟩

private lemma isLUB_withTop_some_of_lt_dense [DenselyOrdered T] {s : Set T} {a b : T}
    (hab : a < b) (hub : ∀ t ∈ s, t ≤ b) (hmem : ∀ m : T, a < m → m < b → m ∈ s) :
    IsLUB (WithTop.some '' s) (WithTop.some b) :=
  isLUB_withTop_some_of_dense hub fun x hxb ↦ by
    obtain ⟨m, hm1, hm2⟩ := exists_between (max_lt hab hxb)
    exact ⟨m, hmem m ((le_max_left a x).trans_lt hm1) hm2, (le_max_right a x).trans_lt hm1⟩

private lemma isGLB_withBot_bot_of_unbounded {s : Set T}
    (hunb : ∀ x : T, ∃ y ∈ s, y < x) : IsGLB (WithBot.some '' s) ⊥ := by
  refine ⟨fun _ _ ↦ bot_le, fun c hc ↦ ?_⟩
  cases c with
  | bot => exact le_rfl
  | coe x =>
    obtain ⟨y, hy_mem, hyx⟩ := hunb x
    exact absurd (WithBot.coe_le_coe.mp (hc ⟨y, hy_mem, rfl⟩)) hyx.not_ge

private lemma isLUB_withTop_top_of_unbounded {s : Set T}
    (hunb : ∀ x : T, ∃ y ∈ s, x < y) : IsLUB (WithTop.some '' s) ⊤ := by
  refine ⟨fun _ _ ↦ le_top, fun c hc ↦ ?_⟩
  cases c with
  | top => exact le_rfl
  | coe x =>
    obtain ⟨y, hy_mem, hxy⟩ := hunb x
    exact absurd (WithTop.coe_le_coe.mp (hc ⟨y, hy_mem, rfl⟩)) hxy.not_ge

/-- Closed bounded interval $[a, b]$ with $a \le b$. -/
def Icc (a b : T) (hab : a ≤ b) : MetricInterval T where
  carrier := Set.Icc a b
  nonempty' := ⟨a, le_rfl, hab⟩
  ordConnected' := Set.ordConnected_Icc
  exists_isGLB_withBot' :=
    ⟨WithBot.some a, isGLB_withBot_some_of_mem ⟨le_rfl, hab⟩ fun _ ht ↦ ht.1⟩
  exists_isLUB_withTop' :=
    ⟨WithTop.some b, isLUB_withTop_some_of_mem ⟨hab, le_rfl⟩ fun _ ht ↦ ht.2⟩

/-- Membership in `MetricInterval.Icc`. -/
@[simp, grind =]
lemma mem_Icc {a b t : T} (hab : a ≤ b) : t ∈ Icc a b hab ↔ a ≤ t ∧ t ≤ b := Iff.rfl

/-- Point interval $[t, t]$, denoted simply by $t$ in the paper. -/
def singleton (t : T) : MetricInterval T := Icc t t le_rfl

/-- Membership in `MetricInterval.singleton`. -/
@[simp, grind =]
lemma mem_singleton {t s : T} : s ∈ singleton t ↔ s = t := by
  rw [singleton, mem_Icc, ← le_antisymm_iff, eq_comm]

/-- Left-closed unbounded interval $[a, +\infty)$. -/
def Ici [NoMaxOrder T] (a : T) : MetricInterval T where
  carrier := Set.Ici a
  nonempty' := ⟨a, le_rfl⟩
  ordConnected' := Set.ordConnected_Ici
  exists_isGLB_withBot' := ⟨WithBot.some a, isGLB_withBot_some_of_mem le_rfl fun _ ht ↦ ht⟩
  exists_isLUB_withTop' := ⟨⊤, isLUB_withTop_top_of_unbounded fun x ↦
    let ⟨y, hy⟩ := exists_gt (max a x)
    ⟨y, (le_max_left a x).trans hy.le, (le_max_right a x).trans_lt hy⟩⟩

/-- Membership in `MetricInterval.Ici`. -/
@[simp, grind =]
lemma mem_Ici [NoMaxOrder T] {a t : T} : t ∈ Ici a ↔ a ≤ t := Iff.rfl

/-- Right-closed unbounded interval $(-\infty, b]$. -/
def Iic [NoMinOrder T] (b : T) : MetricInterval T where
  carrier := Set.Iic b
  nonempty' := ⟨b, le_rfl⟩
  ordConnected' := Set.ordConnected_Iic
  exists_isGLB_withBot' := ⟨⊥, isGLB_withBot_bot_of_unbounded fun x ↦
    let ⟨y, hy⟩ := exists_lt (min b x)
    ⟨y, hy.le.trans (min_le_left b x), hy.trans_le (min_le_right b x)⟩⟩
  exists_isLUB_withTop' := ⟨WithTop.some b, isLUB_withTop_some_of_mem le_rfl fun _ ht ↦ ht⟩

/-- Membership in `MetricInterval.Iic`. -/
@[simp, grind =]
lemma mem_Iic [NoMinOrder T] {b t : T} : t ∈ Iic b ↔ t ≤ b := Iff.rfl

/-- The full timeline $(-\infty, +\infty)$. -/
def univ [Nonempty T] [NoMinOrder T] [NoMaxOrder T] : MetricInterval T where
  carrier := Set.univ
  nonempty' := Set.univ_nonempty
  ordConnected' := Set.ordConnected_univ
  exists_isGLB_withBot' :=
    ⟨⊥, isGLB_withBot_bot_of_unbounded fun x ↦ let ⟨y, hy⟩ := exists_lt x; ⟨y, trivial, hy⟩⟩
  exists_isLUB_withTop' :=
    ⟨⊤, isLUB_withTop_top_of_unbounded fun x ↦ let ⟨y, hy⟩ := exists_gt x; ⟨y, trivial, hy⟩⟩

/-- Membership in `MetricInterval.univ`. -/
@[simp]
lemma mem_univ [Nonempty T] [NoMinOrder T] [NoMaxOrder T] (t : T) :
    t ∈ (univ : MetricInterval T) := trivial

/-- Half-open bounded interval $[a, b)$ over a densely ordered timeline (such as $\mathbb{Q}$). -/
def Ico [DenselyOrdered T] (a b : T) (hab : a < b) : MetricInterval T where
  carrier := Set.Ico a b
  nonempty' := ⟨a, le_rfl, hab⟩
  ordConnected' := Set.ordConnected_Ico
  exists_isGLB_withBot' :=
    ⟨WithBot.some a, isGLB_withBot_some_of_mem ⟨le_rfl, hab⟩ fun _ ht ↦ ht.1⟩
  exists_isLUB_withTop' :=
    ⟨WithTop.some b, isLUB_withTop_some_of_lt_dense hab (fun _ ht ↦ ht.2.le) fun _ h1 h2 ↦
      ⟨h1.le, h2⟩⟩

/-- Membership in `MetricInterval.Ico`. -/
@[simp, grind =]
lemma mem_Ico [DenselyOrdered T] {a b t : T} (hab : a < b) :
    t ∈ Ico a b hab ↔ a ≤ t ∧ t < b := Iff.rfl

/-- Half-open bounded interval $(a, b]$ over a densely ordered timeline (such as $\mathbb{Q}$). -/
def Ioc [DenselyOrdered T] (a b : T) (hab : a < b) : MetricInterval T where
  carrier := Set.Ioc a b
  nonempty' := ⟨b, hab, le_rfl⟩
  ordConnected' := Set.ordConnected_Ioc
  exists_isGLB_withBot' :=
    ⟨WithBot.some a, isGLB_withBot_some_of_lt_dense hab (fun _ ht ↦ ht.1.le) fun _ h1 h2 ↦
      ⟨h1, h2.le⟩⟩
  exists_isLUB_withTop' :=
    ⟨WithTop.some b, isLUB_withTop_some_of_mem ⟨hab, le_rfl⟩ fun _ ht ↦ ht.2⟩

/-- Membership in `MetricInterval.Ioc`. -/
@[simp, grind =]
lemma mem_Ioc [DenselyOrdered T] {a b t : T} (hab : a < b) :
    t ∈ Ioc a b hab ↔ a < t ∧ t ≤ b := Iff.rfl

/-- Open bounded interval $(a, b)$ over a densely ordered timeline (such as $\mathbb{Q}$). -/
def Ioo [DenselyOrdered T] (a b : T) (hab : a < b) : MetricInterval T where
  carrier := Set.Ioo a b
  nonempty' := exists_between hab
  ordConnected' := Set.ordConnected_Ioo
  exists_isGLB_withBot' :=
    ⟨WithBot.some a, isGLB_withBot_some_of_lt_dense hab (fun _ ht ↦ ht.1.le) fun _ h1 h2 ↦ ⟨h1, h2⟩⟩
  exists_isLUB_withTop' :=
    ⟨WithTop.some b, isLUB_withTop_some_of_lt_dense hab (fun _ ht ↦ ht.2.le) fun _ h1 h2 ↦ ⟨h1, h2⟩⟩

/-- Membership in `MetricInterval.Ioo`. -/
@[simp, grind =]
lemma mem_Ioo [DenselyOrdered T] {a b t : T} (hab : a < b) :
    t ∈ Ioo a b hab ↔ a < t ∧ t < b := Iff.rfl

/-- Open unbounded interval $(a, +\infty)$ over a densely ordered timeline without maximum. -/
def Ioi [NoMaxOrder T] [DenselyOrdered T] (a : T) : MetricInterval T where
  carrier := Set.Ioi a
  nonempty' := exists_gt a
  ordConnected' := Set.ordConnected_Ioi
  exists_isGLB_withBot' :=
    ⟨WithBot.some a, isGLB_withBot_some_of_dense (fun _ ht ↦ ht.le) fun _ hxa ↦
      let ⟨m, hm1, hm2⟩ := exists_between hxa; ⟨m, hm1, hm2⟩⟩
  exists_isLUB_withTop' := ⟨⊤, isLUB_withTop_top_of_unbounded fun _ ↦
    let ⟨y, hy⟩ := exists_gt (max a _)
    ⟨y, (le_max_left a _).trans_lt hy, (le_max_right a _).trans_lt hy⟩⟩

/-- Membership in `MetricInterval.Ioi`. -/
@[simp, grind =]
lemma mem_Ioi [NoMaxOrder T] [DenselyOrdered T] {a t : T} : t ∈ Ioi a ↔ a < t := Iff.rfl

/-- Open unbounded interval $(-\infty, b)$ over a densely ordered timeline without minimum. -/
def Iio [NoMinOrder T] [DenselyOrdered T] (b : T) : MetricInterval T where
  carrier := Set.Iio b
  nonempty' := exists_lt b
  ordConnected' := Set.ordConnected_Iio
  exists_isGLB_withBot' := ⟨⊥, isGLB_withBot_bot_of_unbounded fun _ ↦
    let ⟨y, hy⟩ := exists_lt (min b _)
    ⟨y, hy.trans_le (min_le_left b _), hy.trans_le (min_le_right b _)⟩⟩
  exists_isLUB_withTop' :=
    ⟨WithTop.some b, isLUB_withTop_some_of_dense (fun _ ht ↦ ht.le) fun _ hxb ↦
      let ⟨m, hm1, hm2⟩ := exists_between hxb; ⟨m, hm2, hm1⟩⟩

/-- Membership in `MetricInterval.Iio`. -/
@[simp, grind =]
lemma mem_Iio [NoMinOrder T] [DenselyOrdered T] {b t : T} : t ∈ Iio b ↔ t < b := Iff.rfl

end MetricInterval

namespace NonnegMetricInterval

variable {T : Type*} [LinearOrder T] [Zero T]

/-- Non-negative closed bounded interval $[a, b]$ with $0 \le a \le b$. -/
def Icc (a b : T) (ha : 0 ≤ a) (hab : a ≤ b) : NonnegMetricInterval T :=
  ⟨MetricInterval.Icc a b hab, (MetricInterval.isNonneg_iff _).mpr fun _ ht ↦ ha.trans ht.1⟩

/-- Membership in `NonnegMetricInterval.Icc`. -/
@[simp, grind =]
lemma mem_Icc {a b t : T} (ha : 0 ≤ a) (hab : a ≤ b) :
    t ∈ (Icc a b ha hab : MetricInterval T) ↔ a ≤ t ∧ t ≤ b := Iff.rfl

/-- Non-negative point interval $[t, t]$ for $0 \le t$. -/
def singleton (t : T) (ht : 0 ≤ t) : NonnegMetricInterval T :=
  Icc t t ht le_rfl

/-- Membership in `NonnegMetricInterval.singleton`. -/
@[simp, grind =]
lemma mem_singleton {t s : T} (ht : 0 ≤ t) :
    s ∈ (singleton t ht : MetricInterval T) ↔ s = t := by
  rw [singleton, mem_Icc, ← le_antisymm_iff, eq_comm]

/-- Non-negative unbounded ray $[a, +\infty)$ for $0 \le a$. -/
def Ici [NoMaxOrder T] (a : T) (ha : 0 ≤ a) : NonnegMetricInterval T :=
  ⟨MetricInterval.Ici a, (MetricInterval.isNonneg_iff _).mpr fun _ ht ↦ ha.trans ht⟩

/-- Membership in `NonnegMetricInterval.Ici`. -/
@[simp, grind =]
lemma mem_Ici [NoMaxOrder T] {a t : T} (ha : 0 ≤ a) :
    t ∈ (Ici a ha : MetricInterval T) ↔ a ≤ t := Iff.rfl

private lemma nat_sq_ne_two_mul_sq : ∀ b a : ℕ, 0 < b → a ^ 2 ≠ 2 * b ^ 2 := by
  intro b; induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a hb hsq
    have even_of : ∀ n m : ℕ, n ^ 2 = 2 * m → 2 ∣ n := fun n m _ ↦ by
      by_contra hodd; have hm : n % 2 = 1 := by omega
      have : n ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hm]
      omega
    rcases even_of a (b ^ 2) hsq with ⟨k, rfl⟩
    rcases even_of b (k ^ 2) (by linarith) with ⟨m, rfl⟩
    exact ih m (by omega) k (by omega) (by linarith)

private lemma rat_mul_self_ne_two {x : ℚ} (hx : 0 < x) : x * x ≠ 2 := by
  intro hsq
  have hden : (0 : ℚ) < x.den := Nat.cast_pos.mpr x.den_pos
  have hq : ((x.num.natAbs ^ 2 : ℕ) : ℚ) = ((2 * x.den ^ 2 : ℕ) : ℚ) := by
    push_cast
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hx).le]
    have := congrArg (fun z : ℚ ↦ z * (x.den : ℚ) ^ 2) hsq
    rw [← Rat.num_div_den x] at this
    field_simp [pow_ne_zero 2 hden.ne'] at this
    linarith
  exact nat_sq_ne_two_mul_sq x.den x.num.natAbs x.den_pos (Nat.cast_injective hq)

/-- Witness over $\mathbb{Q}$: the open irrational Dedekind interval
$\{q \in \mathbb{Q} \mid 0 < q \land q^2 < 2\}$ is nonempty and convex, yet fails to be a
`MetricInterval ℚ` because $\sqrt{2} \notin \mathbb{Q}$ has no least upper bound in
$\mathbb{Q} \cup \{+\infty\}$. -/
theorem not_exists_isLUB_rat_sqrt_two :
    ¬ ∃ b : WithTop ℚ, IsLUB (WithTop.some '' { q : ℚ | 0 < q ∧ q * q < 2 }) b := by
  rintro ⟨b, hb⟩
  cases b with
  | top =>
    have hle : (⊤ : WithTop ℚ) ≤ WithTop.some 2 := hb.2 (by
      rintro _ ⟨q, hq, rfl⟩; exact WithTop.coe_le_coe.mpr (by nlinarith [hq.1, hq.2]))
    exact (WithTop.coe_lt_top (2 : ℚ)).not_ge hle
  | coe x =>
    have hx_ub : ∀ q : ℚ, 0 < q → q * q < 2 → q ≤ x := fun q hq1 hq2 ↦
      WithTop.coe_le_coe.mp (hb.1 ⟨q, ⟨hq1, hq2⟩, rfl⟩)
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) (hx_ub 1 (by norm_num) (by norm_num))
    let y : ℚ := (2 * x + 2) / (x + 2)
    have hxp : 0 < x + 2 := by linarith
    have hy_pos : 0 < y := div_pos (by linarith) hxp
    have hy_sq : y * y - 2 = 2 * (x * x - 2) / (x + 2) ^ 2 := by dsimp [y]; field_simp; ring
    have hy_sub : x - y = (x * x - 2) / (x + 2) := by dsimp [y]; field_simp; ring
    rcases lt_or_gt_of_ne (rat_mul_self_ne_two hx_pos) with hlt | hgt
    · have h1 : y * y - 2 < 0 := by
        rw [hy_sq]; exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hxp)
      have h2 : x - y < 0 := by rw [hy_sub]; exact div_neg_of_neg_of_pos (by linarith) hxp
      exact (hx_ub y hy_pos (by linarith)).not_gt (by linarith)
    · have h1 : 0 < y * y - 2 := by
        rw [hy_sq]; exact div_pos (by linarith) (sq_pos_of_pos hxp)
      have h2 : 0 < x - y := by rw [hy_sub]; exact div_pos (by linarith) hxp
      have hxy : x ≤ y := WithTop.coe_le_coe.mp (hb.2 (by
        rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩; exact WithTop.coe_le_coe.mpr (by nlinarith)))
      exact (sub_pos.mp h2).not_ge hxy

end NonnegMetricInterval

namespace RelAtom

/-- `RelAtom.map` preserves `arity`. -/
@[simp, grind =] lemma map_arity {Pred : ℕ → Type*} {τ₁ τ₂ : Type*} (f : τ₁ → τ₂)
    (a : RelAtom Pred τ₁) : (a.map f).arity = a.arity := rfl

/-- `RelAtom.map` preserves `pred`. -/
@[simp, grind =] lemma map_pred {Pred : ℕ → Type*} {τ₁ τ₂ : Type*} (f : τ₁ → τ₂)
    (a : RelAtom Pred τ₁) : (a.map f).pred = a.pred := rfl

/-- Arguments of `RelAtom.map`. -/
@[simp, grind =] lemma map_args {Pred : ℕ → Type*} {τ₁ τ₂ : Type*} (f : τ₁ → τ₂)
    (a : RelAtom Pred τ₁) : (a.map f).args = f ∘ a.args := rfl

/-- `RelAtom.map` commutes with function composition. -/
@[simp, grind =] lemma map_comp {Pred : ℕ → Type*} {τ₁ τ₂ τ₃ : Type*} (g : τ₂ → τ₃)
    (f : τ₁ → τ₂) (a : RelAtom Pred τ₁) : (a.map f).map g = a.map (g ∘ f) := rfl

/-- `RelAtom.map` preserves injectivity. -/
lemma map_injective {Pred : ℕ → Type*} {τ₁ τ₂ : Type*} {f : τ₁ → τ₂}
    (hf : Function.Injective f) : Function.Injective (map (Pred := Pred) f) := by
  rintro ⟨ar₁, p₁, args₁⟩ ⟨ar₂, p₂, args₂⟩ hab
  rcases RelAtom.ext_iff.mp hab with ⟨har, hp, hargs⟩
  subst har
  have hp' : p₁ = p₂ := eq_of_heq (by simpa [map] using hp)
  subst hp'
  have hargs' : f ∘ args₁ = f ∘ args₂ := eq_of_heq (by simpa [map] using hargs)
  exact congrArg (mk ar₁ p₁) (funext fun i ↦ hf (congrFun hargs' i))

/-- Mapping a `RelAtom` depends only on the restriction to constants and variables occurring in
the atom. -/
lemma map_congr_vars {Pred : ℕ → Type*} {Const Var τ : Type*} [DecidableEq Var]
    {a : RelAtom Pred (Const ⊕ Var)} {f g : Const ⊕ Var → τ}
    (hc : ∀ c, f (.inl c) = g (.inl c)) (hv : ∀ v ∈ a.vars, f (.inr v) = g (.inr v)) :
    a.map f = a.map g := by
  cases a with
  | mk ar p args =>
    have hargs : f ∘ args = g ∘ args := funext fun i ↦ by
      rcases h : args i with c | v
      · simp [h, hc c]
      · simp only [Function.comp_apply, h]
        refine hv v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [h]⟩)
    exact RelAtom.ext rfl .rfl (heq_of_eq hargs)

end RelAtom

namespace MetricAtom

variable {Pred : ℕ → Type*} {T : Type*} [LinearOrder T] [Zero T]

/-- `MetricAtom.map` commutes with function composition. -/
@[simp, grind =]
lemma map_comp {τ₁ τ₂ τ₃ : Type*} (g : τ₂ → τ₃) (f : τ₁ → τ₂) (m : MetricAtom Pred T τ₁) :
    (m.map f).map g = m.map (g ∘ f) := by
  induction m with
  | top | bot | rel _ => rfl
  | diamondMinus δ _ ih | diamondPlus δ _ ih | boxMinus δ _ ih | boxPlus δ _ ih =>
    exact congrArg _ ih
  | sinceOp δ _ _ ih₁ ih₂ | untilOp δ _ _ ih₁ ih₂ => exact congrArg₂ _ ih₁ ih₂

/-- `MetricAtom.map` preserves injectivity. -/
lemma map_injective {τ₁ τ₂ : Type*} {f : τ₁ → τ₂} (hf : Function.Injective f) :
    Function.Injective (map (Pred := Pred) (T := T) f) := by
  intro m₁; induction m₁ <;> intro m₂ h <;> cases m₂ <;>
    try (first | rfl | exact absurd h (by rintro ⟨⟩))
  · exact congrArg rel (RelAtom.map_injective hf (rel.inj h))
  · rename_i _ _ ih _ _; rcases diamondMinus.inj h with ⟨rfl, hm⟩; exact congrArg _ (ih hm)
  · rename_i _ _ ih _ _; rcases diamondPlus.inj h with ⟨rfl, hm⟩; exact congrArg _ (ih hm)
  · rename_i _ _ ih _ _; rcases boxMinus.inj h with ⟨rfl, hm⟩; exact congrArg _ (ih hm)
  · rename_i _ _ ih _ _; rcases boxPlus.inj h with ⟨rfl, hm⟩; exact congrArg _ (ih hm)
  · rename_i _ _ _ ih₁ ih₂ _ _ _; rcases sinceOp.inj h with ⟨rfl, hm₁, hm₂⟩
    exact congrArg₂ _ (ih₁ hm₁) (ih₂ hm₂)
  · rename_i _ _ _ ih₁ ih₂ _ _ _; rcases untilOp.inj h with ⟨rfl, hm₁, hm₂⟩
    exact congrArg₂ _ (ih₁ hm₁) (ih₂ hm₂)

/-- Mapping a `MetricAtom` depends only on the restriction to constants and variables occurring
in the atom. -/
lemma map_congr_vars {Const Var τ : Type*} [DecidableEq Var]
    {m : MetricAtom Pred T (Const ⊕ Var)} {f g : Const ⊕ Var → τ}
    (hc : ∀ c, f (.inl c) = g (.inl c)) (hv : ∀ v ∈ m.vars, f (.inr v) = g (.inr v)) :
    m.map f = m.map g := by
  induction m with
  | top | bot => rfl
  | rel a => exact congrArg rel (a.map_congr_vars hc hv)
  | diamondMinus δ _ ih | diamondPlus δ _ ih | boxMinus δ _ ih | boxPlus δ _ ih =>
    exact congrArg _ (ih hv)
  | sinceOp δ _ _ ih₁ ih₂ =>
    exact congrArg₂ (sinceOp δ) (ih₁ fun v h ↦ hv v (Finset.mem_union_left _ h))
      (ih₂ fun v h ↦ hv v (Finset.mem_union_right _ h))
  | untilOp δ _ _ ih₁ ih₂ =>
    exact congrArg₂ (untilOp δ) (ih₁ fun v h ↦ hv v (Finset.mem_union_left _ h))
      (ih₂ fun v h ↦ hv v (Finset.mem_union_right _ h))

/-- Every safe variable occurrence is a variable occurrence. -/
lemma safeVars_subset_vars {Const Var : Type*} [DecidableEq Var]
    (m : MetricAtom Pred T (Const ⊕ Var)) : m.safeVars ⊆ m.vars := by
  induction m with
  | top | bot | rel _ => exact Finset.Subset.refl _
  | diamondMinus _ _ ih | diamondPlus _ _ ih | boxMinus _ _ ih | boxPlus _ _ ih => exact ih
  | sinceOp _ _ _ _ ih₂ | untilOp _ _ _ _ ih₂ => exact ih₂.trans Finset.subset_union_right

end MetricAtom

namespace HeadAtom

variable {Pred : ℕ → Type*} {T : Type*} [LinearOrder T] [Zero T]

/-- `HeadAtom.toMetricAtom` commutes with `map`. -/
@[simp, grind =]
lemma toMetricAtom_map {τ₁ τ₂ : Type*} (f : τ₁ → τ₂) (m : HeadAtom Pred T τ₁) :
    (m.map f).toMetricAtom = m.toMetricAtom.map f := by
  induction m with
  | top | rel _ => rfl
  | boxMinus _ _ ih | boxPlus _ _ ih => exact congrArg _ ih

/-- `HeadAtom.map` commutes with function composition. -/
@[simp, grind =]
lemma map_comp {τ₁ τ₂ τ₃ : Type*} (g : τ₂ → τ₃) (f : τ₁ → τ₂) (m : HeadAtom Pred T τ₁) :
    (m.map f).map g = m.map (g ∘ f) := by
  induction m with
  | top | rel _ => rfl
  | boxMinus _ _ ih | boxPlus _ _ ih => exact congrArg _ ih

/-- `HeadAtom.map` preserves injectivity. -/
lemma map_injective {τ₁ τ₂ : Type*} {f : τ₁ → τ₂} (hf : Function.Injective f) :
    Function.Injective (map (Pred := Pred) (T := T) f) := by
  intro m₁; induction m₁ <;> intro m₂ h <;> cases m₂ <;>
    try (first | rfl | exact absurd h (by rintro ⟨⟩))
  · exact congrArg rel (RelAtom.map_injective hf (rel.inj h))
  · rename_i _ _ ih _ _; rcases boxMinus.inj h with ⟨rfl, hm⟩; exact congrArg _ (ih hm)
  · rename_i _ _ ih _ _; rcases boxPlus.inj h with ⟨rfl, hm⟩; exact congrArg _ (ih hm)

/-- Mapping a `HeadAtom` depends only on the restriction to constants and variables occurring
in the atom. -/
lemma map_congr_vars {Const Var τ : Type*} [DecidableEq Var]
    {m : HeadAtom Pred T (Const ⊕ Var)} {f g : Const ⊕ Var → τ}
    (hc : ∀ c, f (.inl c) = g (.inl c)) (hv : ∀ v ∈ m.vars, f (.inr v) = g (.inr v)) :
    m.map f = m.map g := by
  induction m with
  | top => rfl
  | rel a => exact congrArg rel (a.map_congr_vars hc hv)
  | boxMinus _ _ ih | boxPlus _ _ ih => exact congrArg _ (ih hv)

end HeadAtom

namespace Rule

variable {Pred : ℕ → Type*} {T : Type*} [LinearOrder T] [Zero T]

/-- `Rule.map` commutes with function composition. -/
@[simp, grind =]
lemma map_comp {τ₁ τ₂ τ₃ : Type*} (g : τ₂ → τ₃) (f : τ₁ → τ₂) (r : Rule Pred T τ₁) :
    (r.map f).map g = r.map (g ∘ f) :=
  Rule.ext (HeadAtom.map_comp g f r.head)
    (List.map_map.trans (List.map_congr_left fun m _ ↦ MetricAtom.map_comp g f m))
    (List.map_map.trans (List.map_congr_left fun m _ ↦ MetricAtom.map_comp g f m))

/-- `Rule.map` preserves injectivity. -/
lemma map_injective {τ₁ τ₂ : Type*} {f : τ₁ → τ₂} (hf : Function.Injective f) :
    Function.Injective (map (Pred := Pred) (T := T) f) := by
  intro r₁ r₂ hr
  exact Rule.ext (HeadAtom.map_injective hf (congrArg head hr))
    (List.map_injective_iff.mpr (MetricAtom.map_injective hf) (congrArg posBody hr))
    (List.map_injective_iff.mpr (MetricAtom.map_injective hf) (congrArg negBody hr))

private lemma mem_foldr_vars_of_mem {Const Var : Type*} [DecidableEq Var]
    {m : MetricAtom Pred T (Const ⊕ Var)} {ms : List (MetricAtom Pred T (Const ⊕ Var))}
    {v : Var} (hm : m ∈ ms) (hv : v ∈ m.vars) :
    v ∈ ms.foldr (fun m acc ↦ m.vars ∪ acc) ∅ := by
  induction ms with
  | nil => nomatch hm
  | cons a t ih =>
    rcases List.mem_cons.mp hm with rfl | ht
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ (ih ht)

/-- Mapping a `Rule` depends only on constants and variables occurring in the rule. -/
lemma map_congr_vars {Const Var τ : Type*} [DecidableEq Var]
    {r : Rule Pred T (Const ⊕ Var)} {f g : Const ⊕ Var → τ}
    (hc : ∀ c, f (.inl c) = g (.inl c)) (hv : ∀ v ∈ r.vars, f (.inr v) = g (.inr v)) :
    r.map f = r.map g := by
  refine Rule.ext ?_ ?_ ?_
  · exact r.head.map_congr_vars hc fun v h ↦
      hv v (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  · refine List.map_congr_left fun m hm ↦ m.map_congr_vars hc fun v h ↦
      hv v (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_foldr_vars_of_mem hm h)))
  · refine List.map_congr_left fun m hm ↦ m.map_congr_vars hc fun v h ↦
      hv v (Finset.mem_union_right _ (mem_foldr_vars_of_mem hm h))

/-- A variable-free rule lifts trivially to its own grounding even if `Const` is empty. -/
lemma isGroundingOf_map_inl {Const Var : Type*} [DecidableEq Var] (g : Rule Pred T Const) :
    g.IsGroundingOf (g.map (Sum.inl : Const → Const ⊕ Var)) := by
  rw [Rule.isGroundingOf_iff]
  refine ⟨fun _ ↦ none, fun v hv ↦ ?_, by rw [Rule.map_comp]; rfl⟩
  exfalso
  have h1 : ∀ a : RelAtom Pred Const, (a.map (Sum.inl : Const → Const ⊕ Var)).vars = ∅ :=
    fun a ↦ Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      let ⟨_, _, hi⟩ := Finset.mem_biUnion.mp hx; Finset.notMem_empty x hi
  have h2 : ∀ m : MetricAtom Pred T Const, (m.map (Sum.inl : Const → Const ⊕ Var)).vars = ∅ :=
    fun m ↦ by
      induction m with
      | top | bot => rfl
      | rel a => exact h1 a
      | diamondMinus _ _ ih | diamondPlus _ _ ih | boxMinus _ _ ih | boxPlus _ _ ih => exact ih
      | sinceOp _ _ _ ih₁ ih₂ | untilOp _ _ _ ih₁ ih₂ =>
        exact Finset.union_eq_empty.mpr ⟨ih₁, ih₂⟩
  have h3 : ∀ h : HeadAtom Pred T Const, (h.map (Sum.inl : Const → Const ⊕ Var)).vars = ∅ :=
    fun h ↦ by
      induction h with
      | top => rfl
      | rel a => exact h1 a
      | boxMinus _ _ ih | boxPlus _ _ ih => exact ih
  have hfold : ∀ ms : List (MetricAtom Pred T Const),
      (ms.map (MetricAtom.map (Sum.inl : Const → Const ⊕ Var))).foldr
        (fun m acc ↦ m.vars ∪ acc) ∅ = ∅ :=
    List.rec rfl fun a _ ih ↦ Finset.union_eq_empty.mpr ⟨h2 a, ih⟩
  have hvars : (g.map (Sum.inl : Const → Const ⊕ Var)).vars = ∅ :=
    Finset.union_eq_empty.mpr ⟨Finset.union_eq_empty.mpr ⟨h3 g.head, hfold g.posBody⟩,
      hfold g.negBody⟩
  exact Finset.notMem_empty v (hvars ▸ hv)

/-- When `Const` is nonempty, `g` is a grounding of `r` if and only if `g = r.map (Sum.elim id σ)`
for some total variable assignment `σ : Var → Const`. -/
theorem isGroundingOf_iff_exists_total {Const Var : Type*} [DecidableEq Var] [Nonempty Const]
    (g : Rule Pred T Const) (r : Rule Pred T (Const ⊕ Var)) :
    g.IsGroundingOf r ↔ ∃ σ : Var → Const, g = r.map (Sum.elim id σ) := by
  rw [Rule.isGroundingOf_iff]
  constructor
  · rintro ⟨σ, hdom, hmap⟩
    refine ⟨fun v ↦ (σ v).getD (Classical.arbitrary Const), ?_⟩
    refine map_injective (@Option.some_injective Const) ?_
    rw [← hmap, Rule.map_comp]
    refine map_congr_vars (fun _ ↦ rfl) fun v hv ↦ ?_
    rcases Option.isSome_iff_exists.mp (hdom v hv) with ⟨c, hc⟩; simp [hc]
  · rintro ⟨σ, rfl⟩
    refine ⟨some ∘ σ, fun _ _ ↦ rfl, ?_⟩
    rw [Rule.map_comp]
    exact congrArg (r.map ·) (funext fun x ↦ by cases x <;> rfl)

end Rule

end Papers.arxiv_2601_03841
