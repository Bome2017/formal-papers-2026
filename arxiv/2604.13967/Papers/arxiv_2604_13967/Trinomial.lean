module

public import Papers.arxiv_2604_13967.Defs

/-!
# Polar Decomposition in $\mathbb{F}_{q^2}^*$ and Preimage Distribution of the Trinomial

Formalization of Section 2.1 (polar decomposition
$\mathbb{F}_{q^2}^* = \mathbb{F}_q^* \cdot U_{q+1}$ and nonvanishing of $4$-sums of distinct
unit-circle elements) and Section 2.2 (exact preimage cardinalities of the trinomial
$f(x) = x^2 + x^{1-q} + x^{2-q}$ over $\mathbb{F}_{q^2}$) from Haode Yan and Kangquan Li,
*A class of locally differentially $4$-uniform power functions with Niho exponents*
(`arXiv:2604.13967v1`).

## Main declarations

- `Papers.arxiv_2604_13967.fqUnitsFinset_inter_unitCircleFinset`:
  $\mathbb{F}_q^* \cap U_{q+1} = \{1\}$ in characteristic $2$.
- `Papers.arxiv_2604_13967.polarY`, `Papers.arxiv_2604_13967.polarZ`:
  the explicit polar components $y = x^{(q+1) 2^{m-1}} \in \mathbb{F}_q^*$ and
  $z = x y^{-1} \in U_{q+1}$ of $x \in \mathbb{F}_{q^2}^*$.
- `Papers.arxiv_2604_13967.existsUnique_mul_mem_fqUnits_unitCircle`,
  `Papers.arxiv_2604_13967.eq_polarY_and_eq_polarZ_of_mul_eq`:
  Lemma 2, unique factorization $x = y z$ with $y \in \mathbb{F}_q^*$ and
  $z \in U_{q+1}$.
- `Papers.arxiv_2604_13967.eq_or_eq_of_mem_unitCircleFinset_of_add_eq`:
  if $u_1, u_2, u_3, u_4 \in U_{q+1}$ satisfy $u_1 \ne u_2$ and $u_1 + u_2 = u_3 + u_4$, then
  $\{u_1, u_2\} = \{u_3, u_4\}$.
- `Papers.arxiv_2604_13967.add_four_ne_zero_of_mem_unitCircleFinset`,
  `Papers.arxiv_2604_13967.lemma3_sum_four_distinct_unitCircle_ne_zero`:
  Lemma 3, four distinct elements of $U_{q+1}$ cannot sum to $0$.
- `Papers.arxiv_2604_13967.trinomialF`, `Papers.arxiv_2604_13967.trinomialPreimage`:
  the trinomial $f(x) = x^2 + x^{1-q} + x^{2-q}$ (with $0^{-1} = 0$) and its preimage finset
  $f^{-1}(c) = \{x \in \mathbb{F}_{q^2} : f(x) = c\}$.
- `Papers.arxiv_2604_13967.card_trinomialPreimage_zero`,
  `Papers.arxiv_2604_13967.card_trinomialPreimage_one`,
  `Papers.arxiv_2604_13967.card_trinomialPreimage_le_two`,
  `Papers.arxiv_2604_13967.theorem1_trinomialPreimage`:
  Theorem 1, $|f^{-1}(0)| = 3$, $|f^{-1}(1)| = q + 1$, and
  $|f^{-1}(c)| \le 2$ for all $c \in \mathbb{F}_{q^2} \setminus \mathbb{F}_2$.

## Source correspondence

- `locally4.tex`, Section 2.1 (lines 279–293):
  Lemma 2 and Lemma 3.
- `locally4.tex`, Section 2.2 (lines 294–411):
  the trinomial $f(x) = x^2 + x^{1-q} + x^{2-q}$ and Theorem 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13967

/-! ### Section 2.1: Multiplicative subgroup $U_{q+1}$, polar decomposition, and $4$-sums -/

section UnitCircleAndPolar

variable {F : Type*} [Field F] {q m : ℕ}

/-- In characteristic $2$, squaring is additive: $(a + b)^2 = a^2 + b^2$. -/
lemma add_sq_charTwo [CharP F 2] (a b : F) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
    _ = a ^ 2 + b ^ 2 := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- In characteristic $2$, the $2^k$-th power map is additive:
$(a + b)^{2^k} = a^{2^k} + b^{2^k}$. -/
lemma add_pow_two_pow [CharP F 2] (k : ℕ) (a b : F) :
    (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_sq_charTwo, ← pow_mul, ← pow_mul]

/-- The $\mathbb{F}_q^*$-component $y = x^{(q + 1) 2^{m - 1}}$ in the polar decomposition $x = y z$
of $x \in \mathbb{F}_{q^2}^*$ (Lemma 2). -/
def polarY (q m : ℕ) (x : F) : F :=
  x ^ ((q + 1) * 2 ^ (m - 1))

lemma polarY_def (q m : ℕ) (x : F) :
    polarY q m x = x ^ ((q + 1) * 2 ^ (m - 1)) := by
  rfl

/-- The $U_{q+1}$-component $z = x y^{-1}$ in the polar decomposition $x = y z$ of
$x \in \mathbb{F}_{q^2}^*$ (Lemma 2). -/
def polarZ (q m : ℕ) (x : F) : F :=
  x * (polarY q m x)⁻¹

lemma polarZ_def (q m : ℕ) (x : F) :
    polarZ q m x = x * (polarY q m x)⁻¹ := by
  rfl

lemma polarY_ne_zero {x : F} (hx : x ≠ 0) : polarY q m x ≠ 0 :=
  pow_ne_zero _ hx

lemma polarZ_ne_zero {x : F} (hx : x ≠ 0) : polarZ q m x ≠ 0 :=
  mul_ne_zero hx (inv_ne_zero (polarY_ne_zero hx))

/-- For every $x \ne 0$, the polar components satisfy $y z = x$. -/
theorem polarY_mul_polarZ {x : F} (hx : x ≠ 0) :
    polarY q m x * polarZ q m x = x := by
  rw [polarZ, mul_left_comm, mul_inv_cancel₀ (polarY_ne_zero hx), mul_one]

variable [Fintype F]

/-- When $q = 2^m$ ($m \ge 1$) and $|F| = q^2$, the $q$-th power Frobenius map is additive:
$(a + b)^q = a^q + b^q$. -/
lemma add_pow_q (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (a b : F) :
    (a + b) ^ q = a ^ q + b ^ q := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [hq]
  exact add_pow_two_pow m a b

/-- The square of `polarY q m x` equals the norm $x^{q + 1}$. -/
theorem polarY_sq_eq_pow_q_add_one (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) (x : F) :
    (polarY q m x) ^ 2 = x ^ (q + 1) := by
  rw [polarY, ← pow_mul]
  have h2m : 2 ^ (m - 1) * 2 = q := by
    rw [hq, ← pow_succ, Nat.sub_add_cancel hm]
  have hexp : (q + 1) * 2 ^ (m - 1) * 2 = q ^ 2 + q := by
    calc (q + 1) * 2 ^ (m - 1) * 2 = (q + 1) * (2 ^ (m - 1) * 2) := by ring
      _ = (q + 1) * q := by rw [h2m]
      _ = q ^ 2 + q := by ring
  rw [hexp, pow_add, pow_card_eq_self hcard x, mul_comm, ← pow_succ]

variable [DecidableEq F]

lemma one_mem_fqUnitsFinset : (1 : F) ∈ fqUnitsFinset F q := by
  rw [mem_fqUnitsFinset_iff, one_pow]

lemma one_mem_unitCircleFinset : (1 : F) ∈ unitCircleFinset F q := by
  rw [mem_unitCircleFinset_iff, one_pow]

lemma ne_zero_of_mem_fqUnitsFinset (hcard : Fintype.card F = q ^ 2) {y : F}
    (hy : y ∈ fqUnitsFinset F q) : y ≠ 0 :=
  ((mem_fqUnitsFinset_iff_mem_fqFinset hcard).mp hy).2

lemma pow_q_eq_self_of_mem_fqUnitsFinset (hcard : Fintype.card F = q ^ 2) {y : F}
    (hy : y ∈ fqUnitsFinset F q) : y ^ q = y :=
  mem_fqFinset_iff.mp ((mem_fqUnitsFinset_iff_mem_fqFinset hcard).mp hy).1

lemma inv_mem_fqUnitsFinset {y : F} (hy : y ∈ fqUnitsFinset F q) :
    y⁻¹ ∈ fqUnitsFinset F q := by
  rw [mem_fqUnitsFinset_iff] at hy ⊢
  rw [inv_pow, hy, inv_one]

lemma mul_mem_fqUnitsFinset {y₁ y₂ : F} (hy₁ : y₁ ∈ fqUnitsFinset F q)
    (hy₂ : y₂ ∈ fqUnitsFinset F q) : y₁ * y₂ ∈ fqUnitsFinset F q := by
  rw [mem_fqUnitsFinset_iff] at hy₁ hy₂ ⊢
  rw [mul_pow, hy₁, hy₂, mul_one]

lemma div_mem_fqUnitsFinset {y₁ y₂ : F} (hy₁ : y₁ ∈ fqUnitsFinset F q)
    (hy₂ : y₂ ∈ fqUnitsFinset F q) : y₁ / y₂ ∈ fqUnitsFinset F q := by
  rw [div_eq_mul_inv]
  exact mul_mem_fqUnitsFinset hy₁ (inv_mem_fqUnitsFinset hy₂)

lemma inv_mem_unitCircleFinset {u : F} (hu : u ∈ unitCircleFinset F q) :
    u⁻¹ ∈ unitCircleFinset F q := by
  rw [mem_unitCircleFinset_iff] at hu ⊢
  rw [inv_pow, hu, inv_one]

lemma mul_mem_unitCircleFinset {u v : F} (hu : u ∈ unitCircleFinset F q)
    (hv : v ∈ unitCircleFinset F q) : u * v ∈ unitCircleFinset F q := by
  rw [mem_unitCircleFinset_iff] at hu hv ⊢
  rw [mul_pow, hu, hv, mul_one]

lemma div_mem_unitCircleFinset {u v : F} (hu : u ∈ unitCircleFinset F q)
    (hv : v ∈ unitCircleFinset F q) : u / v ∈ unitCircleFinset F q := by
  rw [div_eq_mul_inv]
  exact mul_mem_unitCircleFinset hu (inv_mem_unitCircleFinset hv)

/-- Any element belonging to both $\mathbb{F}_q^*$ and $U_{q+1}$ in $\mathbb{F}_{q^2}$ ($q = 2^m$)
equals $1$. -/
theorem eq_one_of_mem_fqUnitsFinset_of_mem_unitCircleFinset (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {w : F} (hw₁ : w ∈ fqUnitsFinset F q)
    (hw₂ : w ∈ unitCircleFinset F q) : w = 1 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hwq : w ^ q = w := pow_q_eq_self_of_mem_fqUnitsFinset hcard hw₁
  have hwq1 : w ^ (q + 1) = 1 := mem_unitCircleFinset_iff.mp hw₂
  have hw2 : w ^ 2 = 1 := by
    calc w ^ 2 = w * w := sq w
      _ = w ^ q * w := by rw [hwq]
      _ = w ^ (q + 1) := (pow_succ w q).symm
      _ = 1 := hwq1
  have hsq : (w + 1) ^ 2 = 0 := by
    rw [add_sq_charTwo, hw2, one_pow, CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- The intersection of $\mathbb{F}_q^*$ and $U_{q+1}$ in $\mathbb{F}_{q^2}$ ($q = 2^m$) is the
singleton $\{1\}$. -/
theorem fqUnitsFinset_inter_unitCircleFinset (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) :
    fqUnitsFinset F q ∩ unitCircleFinset F q = {1} := by
  ext w
  rw [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hw₁, hw₂⟩
    exact eq_one_of_mem_fqUnitsFinset_of_mem_unitCircleFinset hq hm hcard hw₁ hw₂
  · rintro rfl
    exact ⟨one_mem_fqUnitsFinset, one_mem_unitCircleFinset⟩

/-- For every $x \in \mathbb{F}_{q^2}^*$, the polar component `polarY q m x` belongs to
$\mathbb{F}_q^*$. -/
theorem polarY_mem_fqUnitsFinset (hcard : Fintype.card F = q ^ 2) {x : F}
    (hx : x ≠ 0) : polarY q m x ∈ fqUnitsFinset F q := by
  rw [mem_fqUnitsFinset_iff, polarY, ← pow_mul]
  have hexp : (q + 1) * 2 ^ (m - 1) * (q - 1) = (q ^ 2 - 1) * 2 ^ (m - 1) := by
    have hsq := Nat.sq_sub_sq q 1
    rw [one_pow] at hsq
    calc (q + 1) * 2 ^ (m - 1) * (q - 1) = (q + 1) * (q - 1) * 2 ^ (m - 1) := by ring
      _ = (q ^ 2 - 1) * 2 ^ (m - 1) := by rw [hsq]
  rw [hexp, pow_mul, pow_card_sub_one_eq_one hcard hx, one_pow]

omit [DecidableEq F] in
/-- For every $x \in \mathbb{F}_{q^2}^*$, `(polarY q m x) ^ (q + 1) = x ^ (q + 1)`. -/
theorem polarY_pow_q_add_one (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2)
    {x : F} (hx : x ≠ 0) :
    (polarY q m x) ^ (q + 1) = x ^ (q + 1) := by
  classical
  have hy : polarY q m x ∈ fqUnitsFinset F q := polarY_mem_fqUnitsFinset hcard hx
  calc (polarY q m x) ^ (q + 1)
      = (polarY q m x) ^ q * polarY q m x := pow_succ (polarY q m x) q
    _ = polarY q m x * polarY q m x := by rw [pow_q_eq_self_of_mem_fqUnitsFinset hcard hy]
    _ = (polarY q m x) ^ 2 := (sq (polarY q m x)).symm
    _ = x ^ (q + 1) := polarY_sq_eq_pow_q_add_one hq hm hcard x

/-- For every $x \in \mathbb{F}_{q^2}^*$, the polar component `polarZ q m x` belongs to
$U_{q+1}$. -/
theorem polarZ_mem_unitCircleFinset (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2)
    {x : F} (hx : x ≠ 0) : polarZ q m x ∈ unitCircleFinset F q := by
  rw [mem_unitCircleFinset_iff, polarZ, mul_pow, inv_pow,
    polarY_pow_q_add_one hq hm hcard hx, mul_inv_cancel₀ (pow_ne_zero (q + 1) hx)]

/-- Uniqueness of the polar decomposition $x = y z$ with $y \in \mathbb{F}_q^*$ and
$z \in U_{q+1}$ (Lemma 2). -/
theorem eq_polarY_and_eq_polarZ_of_mul_eq (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x y z : F} (hy : y ∈ fqUnitsFinset F q)
    (hz : z ∈ unitCircleFinset F q) (hxyz : y * z = x) :
    y = polarY q m x ∧ z = polarZ q m x := by
  have hy0 : y ≠ 0 := ne_zero_of_mem_fqUnitsFinset hcard hy
  have hz0 : z ≠ 0 := ne_zero_of_mem_unitCircleFinset hz
  have hx0 : x ≠ 0 := by
    rw [← hxyz]
    exact mul_ne_zero hy0 hz0
  have hpY : polarY q m x ∈ fqUnitsFinset F q := polarY_mem_fqUnitsFinset hcard hx0
  have hpZ : polarZ q m x ∈ unitCircleFinset F q := polarZ_mem_unitCircleFinset hq hm hcard hx0
  have hpY0 : polarY q m x ≠ 0 := polarY_ne_zero hx0
  have hquot_eq : y / polarY q m x = polarZ q m x / z := by
    rw [div_eq_div_iff hpY0 hz0, hxyz, mul_comm (polarZ q m x) (polarY q m x),
      polarY_mul_polarZ hx0]
  have hmem_fq : y / polarY q m x ∈ fqUnitsFinset F q := div_mem_fqUnitsFinset hy hpY
  have hmem_uc : y / polarY q m x ∈ unitCircleFinset F q := by
    rw [hquot_eq]
    exact div_mem_unitCircleFinset hpZ hz
  have hdiv_one : y / polarY q m x = 1 :=
    eq_one_of_mem_fqUnitsFinset_of_mem_unitCircleFinset hq hm hcard hmem_fq hmem_uc
  have hy_eq : y = polarY q m x := (div_eq_one_iff_eq hpY0).mp hdiv_one
  refine ⟨hy_eq, ?_⟩
  have hdiv_z : polarZ q m x / z = 1 := hquot_eq.symm.trans hdiv_one
  exact ((div_eq_one_iff_eq hz0).mp hdiv_z).symm

/-- **Lemma 2** (`\label{xyz}`, `locally4.tex` lines 282–286):
every nonzero element $x \in \mathbb{F}_{q^2}^*$ can be written uniquely in the form $x = y z$
with $y \in \mathbb{F}_q^*$ and $z \in U_{q+1}$. -/
theorem existsUnique_mul_mem_fqUnits_unitCircle (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} (hx : x ≠ 0) :
    ∃! p : F × F, p.1 ∈ fqUnitsFinset F q ∧ p.2 ∈ unitCircleFinset F q ∧ p.1 * p.2 = x := by
  refine ⟨(polarY q m x, polarZ q m x),
    ⟨polarY_mem_fqUnitsFinset hcard hx,
      polarZ_mem_unitCircleFinset hq hm hcard hx,
      polarY_mul_polarZ hx⟩, ?_⟩
  rintro ⟨y, z⟩ ⟨hy, hz, hxyz⟩
  rcases eq_polarY_and_eq_polarZ_of_mul_eq hq hm hcard hy hz hxyz with ⟨rfl, rfl⟩
  rfl

/-- For any two elements $u_1, u_2 \in U_{q+1}$ in $\mathbb{F}_{q^2}$ ($q = 2^m$),
$(u_1 + u_2)^q \cdot (u_1 u_2) = u_1 + u_2$. -/
theorem add_pow_q_mul_mul_of_mem_unitCircleFinset (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {u₁ u₂ : F} (hu₁ : u₁ ∈ unitCircleFinset F q)
    (hu₂ : u₂ ∈ unitCircleFinset F q) :
    (u₁ + u₂) ^ q * (u₁ * u₂) = u₁ + u₂ := by
  have h1 : u₁ ^ q * u₁ = 1 := by
    rw [← pow_succ, mem_unitCircleFinset_iff.mp hu₁]
  have h2 : u₂ ^ q * u₂ = 1 := by
    rw [← pow_succ, mem_unitCircleFinset_iff.mp hu₂]
  calc (u₁ + u₂) ^ q * (u₁ * u₂)
      = (u₁ ^ q + u₂ ^ q) * (u₁ * u₂) := by rw [add_pow_q hq hm hcard]
    _ = (u₁ ^ q * u₁) * u₂ + u₁ * (u₂ ^ q * u₂) := by ring
    _ = 1 * u₂ + u₁ * 1 := by rw [h1, h2]
    _ = u₁ + u₂ := by ring

/-- For any two elements $u_1, u_2 \in U_{q+1}$ in $\mathbb{F}_{q^2}$ ($q = 2^m$),
$u_1 u_2 = (u_1 + u_2) \cdot ((u_1 + u_2)^q)^{-1}$ (matching the identity
$u_1 u_2 = (u_1 + u_2)^{1-q}$ for $u_1 \ne u_2$ on line 578 of `locally4.tex`). -/
theorem mul_eq_add_mul_add_pow_q_inv_of_mem_unitCircleFinset (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {u₁ u₂ : F} (hu₁ : u₁ ∈ unitCircleFinset F q)
    (hu₂ : u₂ ∈ unitCircleFinset F q) (hne : u₁ ≠ u₂) :
    u₁ * u₂ = (u₁ + u₂) * ((u₁ + u₂) ^ q)⁻¹ := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hsum_ne : u₁ + u₂ ≠ 0 := fun h ↦ hne (CharTwo.add_eq_zero.mp h)
  have hpow_ne : (u₁ + u₂) ^ q ≠ 0 := pow_ne_zero q hsum_ne
  apply mul_left_cancel₀ hpow_ne
  rw [add_pow_q_mul_mul_of_mem_unitCircleFinset hq hm hcard hu₁ hu₂,
    mul_left_comm, mul_inv_cancel₀ hpow_ne, mul_one]

/-- Pair-sum uniqueness on $U_{q+1}$ (used in Lemma 3 and in Theorem 3, line 582): if
$u_1, u_2, u_3, u_4 \in U_{q+1}$ satisfy $u_1 \ne u_2$ and $u_1 + u_2 = u_3 + u_4$, then
$(u_3, u_4) = (u_1, u_2)$ or $(u_3, u_4) = (u_2, u_1)$. -/
theorem eq_or_eq_of_mem_unitCircleFinset_of_add_eq (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {u₁ u₂ u₃ u₄ : F}
    (hu₁ : u₁ ∈ unitCircleFinset F q) (hu₂ : u₂ ∈ unitCircleFinset F q)
    (hu₃ : u₃ ∈ unitCircleFinset F q) (hu₄ : u₄ ∈ unitCircleFinset F q)
    (hne : u₁ ≠ u₂) (hsum : u₁ + u₂ = u₃ + u₄) :
    (u₃ = u₁ ∧ u₄ = u₂) ∨ (u₃ = u₂ ∧ u₄ = u₁) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hsum_ne : u₁ + u₂ ≠ 0 := fun h ↦ hne (CharTwo.add_eq_zero.mp h)
  have hpow_ne : (u₁ + u₂) ^ q ≠ 0 := pow_ne_zero q hsum_ne
  have hprod : u₁ * u₂ = u₃ * u₄ := by
    apply mul_left_cancel₀ hpow_ne
    calc (u₁ + u₂) ^ q * (u₁ * u₂) = u₁ + u₂ :=
          add_pow_q_mul_mul_of_mem_unitCircleFinset hq hm hcard hu₁ hu₂
      _ = u₃ + u₄ := hsum
      _ = (u₃ + u₄) ^ q * (u₃ * u₄) :=
          (add_pow_q_mul_mul_of_mem_unitCircleFinset hq hm hcard hu₃ hu₄).symm
      _ = (u₁ + u₂) ^ q * (u₃ * u₄) := by rw [hsum]
  have hquad : (u₃ + u₁) * (u₃ + u₂) = 0 := by
    calc (u₃ + u₁) * (u₃ + u₂)
        = u₃ ^ 2 + (u₁ + u₂) * u₃ + u₁ * u₂ := by ring
      _ = u₃ ^ 2 + (u₃ + u₄) * u₃ + u₃ * u₄ := by rw [hsum, hprod]
      _ = (u₃ + u₃) * (u₃ + u₄) := by ring
      _ = 0 := by rw [CharTwo.add_self_eq_zero, zero_mul]
  rcases mul_eq_zero.mp hquad with h31 | h32
  · left
    have hu3 : u₃ = u₁ := CharTwo.add_eq_zero.mp h31
    refine ⟨hu3, ?_⟩
    rw [hu3] at hsum
    exact (add_right_inj u₁).mp hsum.symm
  · right
    have hu3 : u₃ = u₂ := CharTwo.add_eq_zero.mp h32
    refine ⟨hu3, ?_⟩
    rw [hu3, add_comm u₁ u₂] at hsum
    exact (add_right_inj u₂).mp hsum.symm

/-- **Lemma 3** (`\label{usum}`, `locally4.tex` lines 289–292):
if $u_1, u_2, u_3, u_4 \in U_{q+1}$ with $u_1 \notin \{u_2, u_3, u_4\}$, then
$u_1 + u_2 + u_3 + u_4 \ne 0$. -/
theorem add_four_ne_zero_of_mem_unitCircleFinset (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {u₁ u₂ u₃ u₄ : F}
    (hu₁ : u₁ ∈ unitCircleFinset F q) (hu₂ : u₂ ∈ unitCircleFinset F q)
    (hu₃ : u₃ ∈ unitCircleFinset F q) (hu₄ : u₄ ∈ unitCircleFinset F q)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄) :
    u₁ + u₂ + u₃ + u₄ ≠ 0 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  intro hzero
  have hsum : u₁ + u₂ = u₃ + u₄ := by
    apply CharTwo.add_eq_zero.mp
    calc (u₁ + u₂) + (u₃ + u₄) = u₁ + u₂ + u₃ + u₄ := by ring
      _ = 0 := hzero
  rcases eq_or_eq_of_mem_unitCircleFinset_of_add_eq hq hm hcard hu₁ hu₂ hu₃ hu₄ h12 hsum with
    ⟨h31, _⟩ | ⟨_, h41⟩
  · exact h13 h31.symm
  · exact h14 h41.symm

/-- **Lemma 3** (`\label{usum}`, `locally4.tex` lines 289–292):
four distinct elements $u_0, u_1, u_2, u_3 \in U_{q+1}$ cannot sum to $0$. -/
theorem lemma3_sum_four_distinct_unitCircle_ne_zero (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {u : Fin 4 → F}
    (hu : ∀ i : Fin 4, u i ∈ unitCircleFinset F q) (hinj : Function.Injective u) :
    u 0 + u 1 + u 2 + u 3 ≠ 0 :=
  add_four_ne_zero_of_mem_unitCircleFinset hq hm hcard (hu 0) (hu 1) (hu 2) (hu 3)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))

end UnitCircleAndPolar

/-! ### Section 2.2: The trinomial $f(x) = x^2 + x^{1-q} + x^{2-q}$ and Theorem 1 -/

section Trinomial

variable {F : Type*} [Field F]

/-- The trinomial $f(x) = x^2 + x^{1-q} + x^{2-q} = x^2 + x (x^q)^{-1} + x^2 (x^q)^{-1}$
with the paper's convention $0^{-1} = 0$ (Section 2.2, lines 296–299). -/
def trinomialF (q : ℕ) (x : F) : F :=
  x ^ 2 + x * (x ^ q)⁻¹ + x ^ 2 * (x ^ q)⁻¹

lemma trinomialF_def (q : ℕ) (x : F) :
    trinomialF q x = x ^ 2 + x * (x ^ q)⁻¹ + x ^ 2 * (x ^ q)⁻¹ := by
  rfl

/-- For every nonzero $x \in F$, `trinomialF q x` coincides with the integer-power expression
$x^2 + x^{1-q} + x^{2-q}$. -/
lemma trinomialF_eq_zpow_of_ne_zero (q : ℕ) {x : F} (hx : x ≠ 0) :
    trinomialF q x = x ^ 2 + x ^ (1 - (q : ℤ)) + x ^ (2 - (q : ℤ)) := by
  rw [trinomialF, zpow_sub₀ hx, zpow_sub₀ hx, zpow_one, zpow_two, ← sq, zpow_natCast,
    div_eq_mul_inv, div_eq_mul_inv]

/-- For $q \ge 3$, `trinomialF q x` coincides with $x^2 + x^{1-q} + x^{2-q}$ for all $x \in F$
(including $x = 0$, since $1 - q < 0$ and $2 - q < 0$). -/
lemma trinomialF_eq_zpow {q : ℕ} (hq : 3 ≤ q) (x : F) :
    trinomialF q x = x ^ 2 + x ^ (1 - (q : ℤ)) + x ^ (2 - (q : ℤ)) := by
  by_cases hx : x = 0
  · subst hx
    have h1 : (1 - (q : ℤ)) ≠ 0 := by omega
    have h2 : (2 - (q : ℤ)) ≠ 0 := by omega
    simp [trinomialF, zero_zpow _ h1, zero_zpow _ h2]
  · exact trinomialF_eq_zpow_of_ne_zero q hx

@[simp]
lemma trinomialF_zero (q : ℕ) : trinomialF q (0 : F) = 0 := by
  simp [trinomialF]

@[simp]
lemma trinomialF_one [CharP F 2] (q : ℕ) : trinomialF q (1 : F) = 1 := by
  rw [trinomialF, one_pow, one_pow, inv_one, mul_one, CharTwo.add_self_eq_zero, zero_add]

/-- Factored form of $f(x) + 1$ in characteristic $2$:
$f(x) + 1 = (x + 1) (x (x^q)^{-1} + x + 1)$. -/
lemma trinomialF_add_one [CharP F 2] (q : ℕ) (x : F) :
    trinomialF q x + 1 = (x + 1) * (x * (x ^ q)⁻¹ + x + 1) := by
  have h2x : x + x = 0 := CharTwo.add_self_eq_zero x
  calc trinomialF q x + 1
      = x ^ 2 + x * (x ^ q)⁻¹ + x ^ 2 * (x ^ q)⁻¹ + 1 + (x + x) := by
          rw [h2x, add_zero, trinomialF]
    _ = (x + 1) * (x * (x ^ q)⁻¹ + x + 1) := by ring

/-- For $x \ne 0$, multiplying $f(x)$ by $x^q$ clears the inverse:
$f(x) x^q = x^2 x^q + x + x^2$. -/
lemma trinomialF_mul_pow_q (q : ℕ) {x : F} (hx : x ≠ 0) :
    trinomialF q x * x ^ q = x ^ 2 * x ^ q + x + x ^ 2 := by
  have hxq : x ^ q ≠ 0 := pow_ne_zero q hx
  calc trinomialF q x * x ^ q
      = x ^ 2 * x ^ q + x * ((x ^ q)⁻¹ * x ^ q) + x ^ 2 * ((x ^ q)⁻¹ * x ^ q) := by
          rw [trinomialF]
          ring
    _ = x ^ 2 * x ^ q + x + x ^ 2 := by
          rw [inv_mul_cancel₀ hxq, mul_one, mul_one]

variable [Fintype F] [DecidableEq F] {q m : ℕ}

variable (F) in
/-- The preimage finset $f^{-1}(c) = \{x \in F : f(x) = c\}$ of the trinomial
$f(x) = x^2 + x^{1-q} + x^{2-q}$ (Theorem 1, Eq. on line 304). -/
def trinomialPreimage (q : ℕ) (c : F) : Finset F :=
  Finset.univ.filter fun x : F ↦ trinomialF q x = c

variable (F) in
lemma trinomialPreimage_def (q : ℕ) (c : F) :
    trinomialPreimage F q c = Finset.univ.filter fun x : F ↦ trinomialF q x = c := by
  rfl

@[simp]
lemma mem_trinomialPreimage_iff {q : ℕ} {c x : F} :
    x ∈ trinomialPreimage F q c ↔ trinomialF q x = c := by
  simp [trinomialPreimage]

/-- Characterization of $f^{-1}(0)$ when $q = 2^m$ with $m \ge 1$ even:
$f(x) = 0$ if and only if $x \in \mathbb{F}_4 \setminus \{1\}$ (i.e., $x^4 = x$ and $x \ne 1$). -/
theorem mem_trinomialPreimage_zero_iff (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) {x : F} :
    x ∈ trinomialPreimage F q 0 ↔ x ^ 4 = x ∧ x ≠ 1 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [mem_trinomialPreimage_iff]
  constructor
  · intro hf
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨by ring, zero_ne_one⟩
    · have hmul : x * (x * x ^ q + x + 1) = 0 := by
        calc x * (x * x ^ q + x + 1)
            = x ^ 2 * x ^ q + x + x ^ 2 := by ring
          _ = trinomialF q x * x ^ q := (trinomialF_mul_pow_q q hx0).symm
          _ = 0 := by rw [hf, zero_mul]
      have hrel : x * x ^ q + x + 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hx0
      have hx_eq : x * x ^ q + 1 = x := by
        apply CharTwo.add_eq_zero.mp
        calc (x * x ^ q + 1) + x = x * x ^ q + x + 1 := by ring
          _ = 0 := hrel
      have hxq_eq : x ^ q = x := by
        calc x ^ q = (x * x ^ q + 1) ^ q := by rw [hx_eq]
          _ = (x * x ^ q) ^ q + 1 ^ q := add_pow_q hq hm hcard (x * x ^ q) 1
          _ = x ^ q * x ^ (q ^ 2) + 1 := by
                rw [mul_pow, ← pow_mul, ← sq, one_pow]
          _ = x ^ q * x + 1 := by rw [pow_card_eq_self hcard x]
          _ = x * x ^ q + 1 := by ring
          _ = x := hx_eq
      have hquad : x ^ 2 + x + 1 = 0 := by
        calc x ^ 2 + x + 1 = x * x + x + 1 := by ring
          _ = x * x ^ q + x + 1 := by rw [hxq_eq]
          _ = 0 := hrel
      have hx1 : x ≠ 1 := by
        rintro rfl
        have : (1 : F) = 0 := by
          calc (1 : F) = 1 ^ 2 + (1 + 1) := by
                  rw [CharTwo.add_self_eq_zero, one_pow, add_zero]
            _ = 1 ^ 2 + 1 + 1 := by ring
            _ = 0 := hquad
        exact one_ne_zero this
      have hx4 : x ^ 4 = x := by
        apply CharTwo.add_eq_zero.mp
        calc x ^ 4 + x
            = (x ^ 2 + x) * (x ^ 2 + x + 1) - ((x ^ 3 + x ^ 3) + (x ^ 2 + x ^ 2)) := by ring
          _ = 0 := by
                rw [hquad, CharTwo.add_self_eq_zero (x ^ 3), CharTwo.add_self_eq_zero (x ^ 2),
                  mul_zero, add_zero, sub_self]
      exact ⟨hx4, hx1⟩
  · rintro ⟨hx4, hx1⟩
    by_cases hx0 : x = 0
    · subst hx0
      exact trinomialF_zero q
    · have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (CharTwo.add_eq_zero.mp h)
      have hquad : x ^ 2 + x + 1 = 0 := by
        have hfactor : x * (x + 1) * (x ^ 2 + x + 1) = 0 := by
          calc x * (x + 1) * (x ^ 2 + x + 1)
              = (x ^ 4 + x) + ((x ^ 3 + x ^ 3) + (x ^ 2 + x ^ 2)) := by ring
            _ = 0 := by
                  rw [CharTwo.add_eq_zero.mpr hx4, CharTwo.add_self_eq_zero (x ^ 3),
                    CharTwo.add_self_eq_zero (x ^ 2), add_zero, add_zero]
        exact (mul_eq_zero.mp hfactor).resolve_left (mul_ne_zero hx0 hx1')
      have hx3 : x ^ 3 = 1 := by
        apply mul_right_cancel₀ hx0
        calc x ^ 3 * x = x ^ 4 := by ring
          _ = x := hx4
          _ = 1 * x := (one_mul x).symm
      have hdvd : 3 ∣ q - 1 := by
        rw [hq]
        exact three_dvd_pow_two_sub_one_of_even heven
      rcases hdvd with ⟨k, hk⟩
      have hq_pos : 1 ≤ q := by
        rw [hq]
        exact Nat.one_le_pow m 2 (by decide)
      have hxq1 : x ^ (q - 1) = 1 := by
        rw [hk, pow_mul, hx3, one_pow]
      have hxq : x ^ q = x := by
        calc x ^ q = x ^ (q - 1 + 1) := by rw [Nat.sub_add_cancel hq_pos]
          _ = x ^ (q - 1) * x := pow_succ x (q - 1)
          _ = 1 * x := by rw [hxq1]
          _ = x := one_mul x
      rw [trinomialF, hxq, mul_inv_cancel₀ hx0, sq, mul_assoc, mul_inv_cancel₀ hx0, mul_one, ← sq]
      calc x ^ 2 + 1 + x = x ^ 2 + x + 1 := by ring
        _ = 0 := hquad

/-- Explicit finset description of $f^{-1}(0)$: it is `{x ∈ F | x^4 = x}.erase 1`. -/
theorem trinomialPreimage_zero_eq_erase (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    trinomialPreimage F q 0 = (Finset.univ.filter fun x : F ↦ x ^ 4 = x).erase 1 := by
  ext x
  simp only [mem_trinomialPreimage_zero_iff hq hm heven hcard, Finset.mem_erase,
    Finset.mem_filter, Finset.mem_univ, true_and, and_comm]

/-- **Theorem 1(i)** (`\label{image}` (i), `locally4.tex`
lines 308, 314–327): when $q = 2^m$ with $m \ge 1$ even and $|F| = q^2$,
$|f^{-1}(0)| = 3$. -/
theorem card_trinomialPreimage_zero (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    (trinomialPreimage F q 0).card = 3 := by
  rw [trinomialPreimage_zero_eq_erase hq hm heven hcard]
  have h1 : (1 : F) ∈ Finset.univ.filter fun x : F ↦ x ^ 4 = x := by
    simp
  rw [Finset.card_erase_of_mem h1, card_filter_pow_four_eq_self hq hm hcard]

/-- Characterization of $f^{-1}(1)$ when $q = 2^m$ ($m \ge 1$) and $|F| = q^2$:
$f(x) = 1$ if and only if $x = 1$ or ($x \ne 0$ and $x + 1 \in U_{q+1}$). -/
theorem mem_trinomialPreimage_one_iff (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) {x : F} :
    x ∈ trinomialPreimage F q 1 ↔ x = 1 ∨ (x ≠ 0 ∧ x + 1 ∈ unitCircleFinset F q) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [mem_trinomialPreimage_iff, mem_unitCircleFinset_iff]
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · have hxq0 : x ^ q ≠ 0 := pow_ne_zero q hx0
    have hadd1 : (x + 1) ^ (q + 1) = (x * (x ^ q)⁻¹ + x + 1) * x ^ q + 1 := by
      calc (x + 1) ^ (q + 1)
          = (x + 1) ^ q * (x + 1) := pow_succ (x + 1) q
        _ = (x ^ q + 1 ^ q) * (x + 1) := by rw [add_pow_q hq hm hcard]
        _ = x * ((x ^ q)⁻¹ * x ^ q) + x * x ^ q + x ^ q + 1 := by
              rw [inv_mul_cancel₀ hxq0, one_pow]
              ring
        _ = (x * (x ^ q)⁻¹ + x + 1) * x ^ q + 1 := by ring
    constructor
    · intro hf
      have hfac : (x + 1) * (x * (x ^ q)⁻¹ + x + 1) = 0 := by
        rw [← trinomialF_add_one q x, hf, CharTwo.add_self_eq_zero]
      rcases mul_eq_zero.mp hfac with hx1 | hterm
      · exact Or.inl (CharTwo.add_eq_zero.mp hx1)
      · right
        refine ⟨hx0, ?_⟩
        rw [hadd1, hterm, zero_mul, zero_add]
    · rintro (rfl | ⟨_, huc⟩)
      · exact trinomialF_one q
      · apply CharTwo.add_eq_zero.mp
        rw [trinomialF_add_one q x]
        have hterm0 : (x * (x ^ q)⁻¹ + x + 1) * x ^ q = 0 := by
          apply (add_left_inj 1).mp
          rw [← hadd1, huc, zero_add]
        have hterm : x * (x ^ q)⁻¹ + x + 1 = 0 :=
          (mul_eq_zero.mp hterm0).resolve_right hxq0
        rw [hterm, mul_zero]

/-- **Theorem 1(ii)** (`\label{image}` (ii), `locally4.tex`
lines 309, 329–350): when $q = 2^m$ ($m \ge 1$) and $|F| = q^2$,
$|f^{-1}(1)| = q + 1$. -/
theorem card_trinomialPreimage_one (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (hcard : Fintype.card F = q ^ 2) :
    (trinomialPreimage F q 1).card = q + 1 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [← card_unitCircleFinset hcard]
  refine Finset.card_bij (fun x _ ↦ if x = 1 then 1 else x + 1) ?_ ?_ ?_
  · intro x hx
    rw [mem_trinomialPreimage_one_iff hq hm hcard] at hx
    rcases hx with rfl | ⟨_, huc⟩
    · simp
    · by_cases hx1 : x = 1
      · subst hx1
        simp
      · simp [hx1, huc]
  · intro x₁ hx₁ x₂ hx₂ h
    have hx₁0 : x₁ ≠ 0 := by
      rintro rfl
      rw [mem_trinomialPreimage_iff, trinomialF_zero] at hx₁
      exact zero_ne_one hx₁
    have hx₂0 : x₂ ≠ 0 := by
      rintro rfl
      rw [mem_trinomialPreimage_iff, trinomialF_zero] at hx₂
      exact zero_ne_one hx₂
    by_cases h1 : x₁ = 1 <;> by_cases h2 : x₂ = 1
    · rw [h1, h2]
    · simp only [h1, ↓reduceIte, h2] at h
      exact False.elim (hx₂0 ((add_left_inj 1).mp (by simpa using h.symm)))
    · simp only [h1, ↓reduceIte, h2] at h
      exact False.elim (hx₁0 ((add_left_inj 1).mp (by simpa using h)))
    · simp only [h1, ↓reduceIte, h2] at h
      exact (add_left_inj 1).mp h
  · intro u hu
    by_cases hu1 : u = 1
    · subst hu1
      exact ⟨1, (mem_trinomialPreimage_one_iff hq hm hcard).mpr (Or.inl rfl), by simp⟩
    · have hu0 : u ≠ 0 := ne_zero_of_mem_unitCircleFinset hu
      have hu_add_ne_one : u + 1 ≠ 1 := by
        intro h
        exact hu0 ((add_left_inj 1).mp (by simpa using h))
      have hu_add_ne_zero : u + 1 ≠ 0 := fun h ↦ hu1 (CharTwo.add_eq_zero.mp h)
      have hadd_add : u + 1 + 1 = u := by
        calc u + 1 + 1 = u + (1 + 1) := by ring
          _ = u := by rw [CharTwo.add_self_eq_zero, add_zero]
      refine ⟨u + 1, (mem_trinomialPreimage_one_iff hq hm hcard).mpr
        (Or.inr ⟨hu_add_ne_zero, ?_⟩), ?_⟩
      · rw [hadd_add]
        exact hu
      · simp [hu_add_ne_one, hadd_add]

/-- Auxiliary rational expression $p(x) = (x (x^q)^{-1} + x + 1)^{-1}$ used to linearize the
preimage equation $f(x) = c$ for $c \notin \mathbb{F}_2$. -/
private def trinomialAuxP (q : ℕ) (x : F) : F :=
  (x * (x ^ q)⁻¹ + x + 1)⁻¹

private lemma trinomialAuxP_spec (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2)
    {c x : F} (hc : c ∉ gf2Finset F) (hx : x ∈ trinomialPreimage F q c) :
    x + 1 = (c + 1) * trinomialAuxP q x ∧
      (trinomialAuxP q x) ^ q = (c + 1) * (trinomialAuxP q x) ^ 2 + 1 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [mem_gf2Finset_iff, not_or] at hc
  rcases hc with ⟨hc0, hc1⟩
  have hc1' : c + 1 ≠ 0 := fun h ↦ hc1 (CharTwo.add_eq_zero.mp h)
  have hf : trinomialF q x = c := mem_trinomialPreimage_iff.mp hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hc0 (hf.symm.trans (trinomialF_zero q))
  have hxq0 : x ^ q ≠ 0 := pow_ne_zero q hx0
  let A : F := x * (x ^ q)⁻¹ + x + 1
  have hfac : (x + 1) * A = c + 1 := by
    dsimp [A]
    rw [← trinomialF_add_one q x, hf]
  have hA0 : A ≠ 0 := right_ne_zero_of_mul (hfac.symm ▸ hc1')
  have hx_add_one : x + 1 = (c + 1) * trinomialAuxP q x := by
    change x + 1 = (c + 1) * A⁻¹
    rw [← hfac, mul_assoc, mul_inv_cancel₀ hA0, mul_one]
  refine ⟨hx_add_one, ?_⟩
  have hAq : A ^ q = x ^ q * x⁻¹ + x ^ q + 1 := by
    dsimp [A]
    rw [add_pow_q hq hm hcard, add_pow_q hq hm hcard, mul_pow, inv_pow, ← pow_mul, ← sq,
      pow_card_eq_self hcard x, one_pow]
  have hmul_Aq : x * (x ^ q)⁻¹ * A ^ q = A := by
    rw [hAq]
    calc x * (x ^ q)⁻¹ * (x ^ q * x⁻¹ + x ^ q + 1)
        = (x * x⁻¹) * ((x ^ q)⁻¹ * x ^ q) + x * ((x ^ q)⁻¹ * x ^ q) + x * (x ^ q)⁻¹ := by ring
      _ = 1 * 1 + x * 1 + x * (x ^ q)⁻¹ := by rw [mul_inv_cancel₀ hx0, inv_mul_cancel₀ hxq0]
      _ = x * (x ^ q)⁻¹ + x + 1 := by ring
  have hA_plus : A + (x + 1) = x * (x ^ q)⁻¹ := by
    dsimp [A]
    calc x * (x ^ q)⁻¹ + x + 1 + (x + 1)
        = x * (x ^ q)⁻¹ + (x + x) + (1 + 1) := by ring
      _ = x * (x ^ q)⁻¹ := by
            rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
  have hrelA : A ^ 2 * A ^ q + (c + 1) * A ^ q = A ^ 2 := by
    calc A ^ 2 * A ^ q + (c + 1) * A ^ q
        = A ^ 2 * A ^ q + (x + 1) * A * A ^ q := by rw [hfac]
      _ = A * ((A + (x + 1)) * A ^ q) := by ring
      _ = A * A := by rw [hA_plus, hmul_Aq]
      _ = A ^ 2 := (sq A).symm
  let p : F := trinomialAuxP q x
  have hpA : p * A = 1 := inv_mul_cancel₀ hA0
  have hpAq : p ^ q * A ^ q = 1 := by
    rw [← mul_pow, hpA, one_pow]
  change p ^ q = (c + 1) * p ^ 2 + 1
  calc p ^ q
      = (p * A) ^ 2 * p ^ q := by rw [hpA, one_pow, one_mul]
    _ = A ^ 2 * (p ^ 2 * p ^ q) := by ring
    _ = (A ^ 2 * A ^ q + (c + 1) * A ^ q) * (p ^ 2 * p ^ q) := by rw [hrelA]
    _ = (c + 1) * p ^ 2 * (p ^ q * A ^ q) + (p * A) ^ 2 * (p ^ q * A ^ q) := by ring
    _ = (c + 1) * p ^ 2 + 1 := by rw [hpAq, hpA, one_pow, mul_one, mul_one]

/-- **Theorem 1(iii)** (`\label{image}` (iii), `locally4.tex`
lines 310, 357–410): when $q = 2^m$ with $m \ge 1$ even and $|F| = q^2$,
$|f^{-1}(c)| \le 2$ for all $c \in \mathbb{F}_{q^2} \setminus \mathbb{F}_2$. -/
theorem card_trinomialPreimage_le_two (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) {c : F} (hc : c ∉ gf2Finset F) :
    (trinomialPreimage F q c).card ≤ 2 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hc1 : c ≠ 1 := by
    intro h
    exact hc (mem_gf2Finset_iff.mpr (Or.inr h))
  have hc1' : c + 1 ≠ 0 := fun h ↦ hc1 (CharTwo.add_eq_zero.mp h)
  let S := trinomialPreimage F q c
  have huniq : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ x₃ ∈ S, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ = x₃ := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ h12 h13
    rcases trinomialAuxP_spec hq hm hcard hc hx₁ with ⟨hx₁_eq, hp₁_eq⟩
    rcases trinomialAuxP_spec hq hm hcard hc hx₂ with ⟨hx₂_eq, hp₂_eq⟩
    rcases trinomialAuxP_spec hq hm hcard hc hx₃ with ⟨hx₃_eq, hp₃_eq⟩
    let p₁ := trinomialAuxP q x₁
    let p₂ := trinomialAuxP q x₂
    let p₃ := trinomialAuxP q x₃
    have hinj : ∀ {a b : F}, a + 1 = (c + 1) * trinomialAuxP q a →
        b + 1 = (c + 1) * trinomialAuxP q b → trinomialAuxP q a = trinomialAuxP q b → a = b := by
      intro a b ha hb hp
      apply (add_left_inj 1).mp
      rw [ha, hb, hp]
    have hp12 : p₁ + p₂ ≠ 0 := fun h ↦ h12 (hinj hx₁_eq hx₂_eq (CharTwo.add_eq_zero.mp h))
    have hp13 : p₁ + p₃ ≠ 0 := fun h ↦ h13 (hinj hx₁_eq hx₃_eq (CharTwo.add_eq_zero.mp h))
    have hd2 : (p₁ + p₂) ^ q = (c + 1) * (p₁ + p₂) ^ 2 := by
      calc (p₁ + p₂) ^ q = p₁ ^ q + p₂ ^ q := add_pow_q hq hm hcard p₁ p₂
        _ = ((c + 1) * p₁ ^ 2 + 1) + ((c + 1) * p₂ ^ 2 + 1) := by rw [hp₁_eq, hp₂_eq]
        _ = (c + 1) * (p₁ ^ 2 + p₂ ^ 2) + (1 + 1) := by ring
        _ = (c + 1) * (p₁ + p₂) ^ 2 := by
              rw [CharTwo.add_self_eq_zero, add_zero, add_sq_charTwo]
    have hd3 : (p₁ + p₃) ^ q = (c + 1) * (p₁ + p₃) ^ 2 := by
      calc (p₁ + p₃) ^ q = p₁ ^ q + p₃ ^ q := add_pow_q hq hm hcard p₁ p₃
        _ = ((c + 1) * p₁ ^ 2 + 1) + ((c + 1) * p₃ ^ 2 + 1) := by rw [hp₁_eq, hp₃_eq]
        _ = (c + 1) * (p₁ ^ 2 + p₃ ^ 2) + (1 + 1) := by ring
        _ = (c + 1) * (p₁ + p₃) ^ 2 := by
              rw [CharTwo.add_self_eq_zero, add_zero, add_sq_charTwo]
    let u : F := (p₁ + p₂) / (p₁ + p₃)
    have hu0 : u ≠ 0 := div_ne_zero hp12 hp13
    have hu_pow : u ^ q = u ^ 2 := by
      dsimp [u]
      rw [div_pow, div_pow, hd2, hd3, mul_div_mul_left _ _ hc1']
    have hu1 : u = 1 :=
      ((pow_q_eq_sq_iff_of_even hq hm heven hcard).mp hu_pow).resolve_left hu0
    have hd_eq : p₁ + p₂ = p₁ + p₃ := (div_eq_one_iff_eq hp13).mp hu1
    have hp23 : p₂ = p₃ := (add_right_inj p₁).mp hd_eq
    exact hinj hx₂_eq hx₃_eq hp23
  by_cases h : ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂
  · rcases h with ⟨x₁, hx₁, x₂, hx₂, h12⟩
    have hsub : S ⊆ {x₁, x₂} := by
      intro x₃ hx₃
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases h13 : x₁ = x₃
      · exact Or.inl h13.symm
      · exact Or.inr (huniq x₁ hx₁ x₂ hx₂ x₃ hx₃ h12 h13).symm
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  · push Not at h
    exact le_trans (Finset.card_le_one.mpr h) (by decide)

/-- **Theorem 1** (`\label{image}`, `locally4.tex` lines 301–312):
for the trinomial $f(x) = x^2 + x^{1-q} + x^{2-q}$ over $\mathbb{F}_{q^2}$ with $q = 2^m$ and $m$
a positive even integer:
(i) $|f^{-1}(0)| = 3$;
(ii) $|f^{-1}(1)| = q + 1$; and
(iii) $|f^{-1}(c)| \le 2$ for all $c \in \mathbb{F}_{q^2} \setminus \mathbb{F}_2$. -/
theorem theorem1_trinomialPreimage (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    (trinomialPreimage F q 0).card = 3 ∧
      (trinomialPreimage F q 1).card = q + 1 ∧
      ∀ c : F, c ∉ gf2Finset F → (trinomialPreimage F q c).card ≤ 2 :=
  ⟨card_trinomialPreimage_zero hq hm heven hcard,
    card_trinomialPreimage_one hq hm hcard,
    fun _ hc ↦ card_trinomialPreimage_le_two hq hm heven hcard hc⟩

/-- For every $c \ne 1$ in $\mathbb{F}_{q^2}$ ($q = 2^m$, $m \ge 1$ even), the set of nonzero
solutions $t \in \mathbb{F}_{q^2}^*$ to $f(t) = c$ has cardinality at most $2$ (since
$0 \in f^{-1}(0)$ leaves $3 - 1 = 2$ nonzero solutions when $c = 0$, and $|f^{-1}(c)| \le 2$ when
$c \notin \mathbb{F}_2$). -/
theorem card_erase_zero_trinomialPreimage_le_two (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) {c : F} (hc : c ≠ 1) :
    ((trinomialPreimage F q c).erase 0).card ≤ 2 := by
  by_cases hc0 : c = 0
  · subst hc0
    have h0 : (0 : F) ∈ trinomialPreimage F q 0 := by
      rw [mem_trinomialPreimage_iff, trinomialF_zero]
    rw [Finset.card_erase_of_mem h0, card_trinomialPreimage_zero hq hm heven hcard]
  · have hc_notMem : c ∉ gf2Finset F := by
      rw [mem_gf2Finset_iff, not_or]
      exact ⟨hc0, hc⟩
    exact le_trans Finset.card_erase_le
      (card_trinomialPreimage_le_two hq hm heven hcard hc_notMem)

/-- Corollary of Theorem 1 used directly in Theorem 3 (`\label{deltab}`, line 582): for any
$b \ne 1$ in $\mathbb{F}_{q^2}$ ($q = 2^m$, $m \ge 1$ even), there are at most two nonzero elements
$t \in \mathbb{F}_{q^2}^*$ such that $(f(t))^2 = b$. -/
theorem card_filter_ne_zero_trinomialF_sq_eq_le_two (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) {b : F} (hb : b ≠ 1) :
    (Finset.univ.filter fun t : F ↦ t ≠ 0 ∧ (trinomialF q t) ^ 2 = b).card ≤ 2 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  let S := Finset.univ.filter fun t : F ↦ t ≠ 0 ∧ (trinomialF q t) ^ 2 = b
  change S.card ≤ 2
  by_cases hne : S.Nonempty
  · rcases hne with ⟨t₀, ht₀⟩
    have ht₀' := (Finset.mem_filter.mp ht₀).2
    let c := trinomialF q t₀
    have hc2 : c ^ 2 = b := ht₀'.2
    have hc1 : c ≠ 1 := by
      intro hc1
      apply hb
      rw [← hc2, hc1, one_pow]
    have hsub : S ⊆ (trinomialPreimage F q c).erase 0 := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨ht0, htb⟩
      rw [Finset.mem_erase, mem_trinomialPreimage_iff]
      refine ⟨ht0, ?_⟩
      apply CharTwo.add_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [add_sq_charTwo, htb, hc2, CharTwo.add_self_eq_zero]
    exact le_trans (Finset.card_le_card hsub)
      (card_erase_zero_trinomialPreimage_le_two hq hm heven hcard hc1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    decide

end Trinomial

end Papers.arxiv_2604_13967
