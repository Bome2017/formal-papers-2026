module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, "Power monoids and
   their arithmetic: a survey", arXiv:2602.15754, https://arxiv.org/abs/2602.15754. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2602_15754.FactorizationClasses

/-!
# Structural Arithmetic of Power Monoids (Sections 4.1–4.2)

This module formalizes Sections 4.1 and 4.2 of Salvatore Tringali, *Power monoids and their
arithmetic: a survey* (`arXiv:2602.15754`): containment and cardinality inequalities for power
monoids, Dedekind-finiteness, ACCP, factorability, divisor-closedness, and cancellativity.

## Main declarations

- `Papers.arxiv_2602_15754.reducedFinPowerMonoid_subset_of_twoSidedDvd` (Eq. 4) and
  `Papers.arxiv_2602_15754.restrictedFinPowerMonoid_ncard_le_ncard_mul` (Eq. 5).
- `Papers.arxiv_2602_15754.reducedFinPowerMonoid_subsingleton_units`,
  `Papers.arxiv_2602_15754.reducedFinPowerMonoid_isDedekindFiniteMonoid`,
  `Papers.arxiv_2602_15754.reducedFinPowerMonoid_isACCPTwoSidedMonoid`,
  `Papers.arxiv_2602_15754.reducedFinPowerMonoid_isFactorableMonoid`,
  `Papers.arxiv_2602_15754.reducedFinPowerMonoidSubmonoid_isDivisorClosed`:
  Theorem 4.1 (`thm:ACC-and-Dedekind-finiteness`).
- `Papers.arxiv_2602_15754.isUnit_restrictedFinPowerMonoid_iff`,
  `Papers.arxiv_2602_15754.isUnit_finPowerSemigroup_iff`,
  `Papers.arxiv_2602_15754.restrictedFinPowerMonoid_isDivisorClosed_iff`,
  `Papers.arxiv_2602_15754.restrictedFinPowerMonoid_isDedekindFiniteMonoid`,
  `Papers.arxiv_2602_15754.finPowerSemigroup_isDedekindFiniteMonoid_iff`,
  `Papers.arxiv_2602_15754.restrictedFinPowerMonoid_isACCPTwoSidedMonoid`,
  `Papers.arxiv_2602_15754.restrictedFinPowerMonoid_isFactorableMonoid`:
  Theorem 4.2 (`thm:divisor-closedness`).
- `Papers.arxiv_2602_15754.cancellativity_tfae`:
  Proposition 4.3 (`prop:cancellativity`).

## Source correspondence

- `sec_04.tex` (Sections 4.1–4.2):
  - Eq. (4) (`eq:to-divide-implies-to-be-contained`) and Eq. (5) (`equ:increasing-size`).
  - Theorem 4.1 (`thm:ACC-and-Dedekind-finiteness`) and Theorem 4.2 (`thm:divisor-closedness`).
  - Proposition 4.3 (`prop:cancellativity`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_15754

open scoped Pointwise

/-- Scoped `Monoid` structure on `FinPowerSemigroup H` with identity `{1_H}` when `H` is a
monoid. -/
scoped instance instMonoidFinPowerSemigroup {H : Type*} [Monoid H] :
    Monoid (FinPowerSemigroup H) where
  one := FinPowerSemigroup.singleton 1
  one_mul X := SetLike.coe_injective (by
    change ({(1 : H)} : Set H) * (X : Set H) = (X : Set H)
    rw [Set.singleton_one, one_mul])
  mul_one X := SetLike.coe_injective (by
    change (X : Set H) * ({(1 : H)} : Set H) = (X : Set H)
    rw [Set.singleton_one, mul_one])

@[simp, grind =]
lemma coe_one_finPowerSemigroup {H : Type*} [Monoid H] :
    ((1 : FinPowerSemigroup H) : Set H) = {1} := rfl

@[simp, grind =]
lemma mem_one_finPowerSemigroup_iff {H : Type*} [Monoid H] {x : H} :
    x ∈ (1 : FinPowerSemigroup H) ↔ x = 1 :=
  Set.mem_singleton_iff

/-! ### Fundamental Containment and Cardinality Inequalities (Eqs. 4 and 5) -/

section ContainmentAndCardinality

variable {H : Type*} [Monoid H]

/-- **Eq. (4) (`eq:to-divide-implies-to-be-contained`)**: If $X$ two-sided divides $Y$ in
$\mathcal{P}_{\mathrm{fin},1}(H)$, then $X \subseteq Y$. -/
theorem reducedFinPowerMonoid_subset_of_twoSidedDvd {X Y : ReducedFinPowerMonoid H}
    (hdvd : TwoSidedDvd (ReducedFinPowerMonoid H) X Y) : (X : Set H) ⊆ (Y : Set H) := by
  obtain ⟨U, V, rfl⟩ := hdvd
  intro x hx
  exact ReducedFinPowerMonoid.mem_mul.mpr
    ⟨1 * x, ReducedFinPowerMonoid.mem_mul.mpr ⟨1, U.one_mem, x, hx, rfl⟩,
      1, V.one_mem, by simp⟩

/-- Cardinality monotonicity for two-sided divisibility in $\mathcal{P}_{\mathrm{fin},1}(H)$:
if $X \mid_{\mathcal{P}_{\mathrm{fin},1}(H)} Y$, then $|X| \le |Y|$. -/
lemma reducedFinPowerMonoid_ncard_le_of_twoSidedDvd {X Y : ReducedFinPowerMonoid H}
    (hdvd : TwoSidedDvd (ReducedFinPowerMonoid H) X Y) :
    (X : Set H).ncard ≤ (Y : Set H).ncard :=
  Set.ncard_le_ncard (reducedFinPowerMonoid_subset_of_twoSidedDvd hdvd) Y.coe_finite

/-- **Eq. (5) (`equ:increasing-size`)**: For all $X, Y \in \mathcal{P}_{\mathrm{fin},\times}(H)$,
$|XY| \ge \max(|X|, |Y|)$. -/
theorem restrictedFinPowerMonoid_ncard_le_ncard_mul (X Y : RestrictedFinPowerMonoid H) :
    max (X : Set H).ncard (Y : Set H).ncard ≤
      ((X * Y : RestrictedFinPowerMonoid H) : Set H).ncard := by
  refine max_le ?_ ?_
  · obtain ⟨v, hvY, hv⟩ := Y.exists_isUnit
    have hinj : Function.Injective (fun x : H ↦ x * v) := hv.mul_left_injective
    have himg : (fun x : H ↦ x * v) '' (X : Set H) ⊆ (X * Y : RestrictedFinPowerMonoid H) := by
      rintro _ ⟨x, hx, rfl⟩
      exact RestrictedFinPowerMonoid.mem_mul.mpr ⟨x, hx, v, hvY, rfl⟩
    calc (X : Set H).ncard
        = ((fun x : H ↦ x * v) '' (X : Set H)).ncard := (Set.ncard_image_of_injective _ hinj).symm
      _ ≤ ((X * Y : RestrictedFinPowerMonoid H) : Set H).ncard :=
          Set.ncard_le_ncard himg (X * Y).coe_finite
  · obtain ⟨u, huX, hu⟩ := X.exists_isUnit
    have hinj : Function.Injective (fun y : H ↦ u * y) := hu.mul_right_injective
    have himg : (fun y : H ↦ u * y) '' (Y : Set H) ⊆ (X * Y : RestrictedFinPowerMonoid H) := by
      rintro _ ⟨y, hy, rfl⟩
      exact RestrictedFinPowerMonoid.mem_mul.mpr ⟨u, huX, y, hy, rfl⟩
    calc (Y : Set H).ncard
        = ((fun y : H ↦ u * y) '' (Y : Set H)).ncard := (Set.ncard_image_of_injective _ hinj).symm
      _ ≤ ((X * Y : RestrictedFinPowerMonoid H) : Set H).ncard :=
          Set.ncard_le_ncard himg (X * Y).coe_finite

end ContainmentAndCardinality

/-! ### Theorem 4.1 (`thm:ACC-and-Dedekind-finiteness`) -/

section Theorem41

variable (H : Type*) [Monoid H]

/-- **Theorem 4.1(i), unit group**: The unit group of $\mathcal{P}_{\mathrm{fin},1}(H)$ is
trivial. -/
theorem reducedFinPowerMonoid_subsingleton_units :
    Subsingleton (ReducedFinPowerMonoid H)ˣ := by
  refine ⟨fun u v ↦ Units.ext ?_⟩
  have hu : u.1 = 1 := by
    apply ReducedFinPowerMonoid.ext
    intro x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · exact reducedFinPowerMonoid_subset_of_twoSidedDvd ⟨1, u.2, by simp [u.mul_inv]⟩ hx
    · rw [ReducedFinPowerMonoid.mem_one_iff.mp hx]
      exact u.1.one_mem
  have hv : v.1 = 1 := by
    apply ReducedFinPowerMonoid.ext
    intro x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · exact reducedFinPowerMonoid_subset_of_twoSidedDvd ⟨1, v.2, by simp [v.mul_inv]⟩ hx
    · rw [ReducedFinPowerMonoid.mem_one_iff.mp hx]
      exact v.1.one_mem
  rw [hu, hv]

/-- **Theorem 4.1(i), Dedekind-finiteness**: $\mathcal{P}_{\mathrm{fin},1}(H)$ is a
Dedekind-finite monoid. -/
theorem reducedFinPowerMonoid_isDedekindFiniteMonoid :
    IsDedekindFiniteMonoid (ReducedFinPowerMonoid H) := by
  refine ⟨fun {X Y} hXY ↦ ?_⟩
  have hX : X = 1 := ReducedFinPowerMonoid.ext fun x ↦
    ⟨fun hx ↦ reducedFinPowerMonoid_subset_of_twoSidedDvd ⟨1, Y, by simp [hXY]⟩ hx,
     fun hx ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hx) ▸ X.one_mem⟩
  have hY : Y = 1 := ReducedFinPowerMonoid.ext fun y ↦
    ⟨fun hy ↦ reducedFinPowerMonoid_subset_of_twoSidedDvd ⟨X, 1, by simp [hXY]⟩ hy,
     fun hy ↦ (ReducedFinPowerMonoid.mem_one_iff.mp hy) ▸ Y.one_mem⟩
  subst hX hY
  exact mul_one 1

/-- **Theorem 4.1(i), ACCP**: $\mathcal{P}_{\mathrm{fin},1}(H)$ satisfies the ascending chain
condition on principal two-sided ideals. -/
theorem reducedFinPowerMonoid_isACCPTwoSidedMonoid :
    IsACCPTwoSidedMonoid (ReducedFinPowerMonoid H) := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  have hlt : ∀ n : ℕ, (f (n + 1) : Set H).ncard < (f n : Set H).ncard := by
    intro n
    obtain ⟨h1, h2⟩ := hf n
    have hsub : (f (n + 1) : Set H) ⊆ (f n : Set H) :=
      reducedFinPowerMonoid_subset_of_twoSidedDvd h1
    have hne : (f (n + 1) : Set H) ≠ (f n : Set H) := fun heq ↦
      h2 (SetLike.coe_injective heq ▸ ⟨1, 1, by simp⟩)
    exact (Set.ncard_lt_ncard (ssubset_of_subset_of_ne hsub hne) (f n).coe_finite)
  have hle : ∀ n : ℕ, (f n : Set H).ncard + n ≤ (f 0 : Set H).ncard := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hlt n
      omega
  have := hle ((f 0 : Set H).ncard + 1)
  omega

/-- **Theorem 4.1(i), factorability**: $\mathcal{P}_{\mathrm{fin},1}(H)$ is factorable. -/
theorem reducedFinPowerMonoid_isFactorableMonoid :
    IsFactorableMonoid (ReducedFinPowerMonoid H) :=
  IsFactorableMonoid.of_isDedekindFiniteMonoid_of_accpTwoSided
    (reducedFinPowerMonoid_isACCPTwoSidedMonoid H)

variable {H}

/-- The canonical image submonoid of $\mathcal{P}_{\mathrm{fin},1}(K)$ inside
$\mathcal{P}_{\mathrm{fin},1}(H)$ for a submonoid $K \le H$. -/
def reducedFinPowerMonoidSubmonoid (K : Submonoid H) : Submonoid (ReducedFinPowerMonoid H) where
  carrier := {X : ReducedFinPowerMonoid H | (X : Set H) ⊆ (K : Set H)}
  one_mem' _ hx := by
    rw [ReducedFinPowerMonoid.mem_one_iff.mp hx]
    exact K.one_mem
  mul_mem' hX hY _ hz := by
    obtain ⟨x, hx, y, hy, rfl⟩ := ReducedFinPowerMonoid.mem_mul.mp hz
    exact K.mul_mem (hX hx) (hY hy)

/-- Canonical monoid isomorphism $\mathcal{P}_{\mathrm{fin},1}(K) \simeq^*
\text{reducedFinPowerMonoidSubmonoid } K$. -/
def reducedFinPowerMonoidSubmonoidEquiv (K : Submonoid H) :
    ReducedFinPowerMonoid K ≃* reducedFinPowerMonoidSubmonoid K where
  toFun X := ⟨⟨Subtype.val '' (X : Set K), X.coe_finite.image _, ⟨1, X.one_mem, rfl⟩⟩,
    by rintro _ ⟨k, _, rfl⟩; exact k.2⟩
  invFun Y :=
    ⟨{k : K | (k : H) ∈ Y.1}, Y.1.coe_finite.preimage Subtype.val_injective.injOn, Y.1.one_mem⟩
  left_inv X := ReducedFinPowerMonoid.ext fun k ↦ by
    change (k : H) ∈ Subtype.val '' (X : Set K) ↔ k ∈ X
    refine ⟨?_, fun hk ↦ ⟨k, hk, rfl⟩⟩
    rintro ⟨k', hk', hkk'⟩
    exact Subtype.ext hkk' ▸ hk'
  right_inv Y := Subtype.ext (ReducedFinPowerMonoid.ext fun x ↦ by
    change x ∈ Subtype.val '' {k : K | (k : H) ∈ Y.1} ↔ x ∈ Y.1
    refine ⟨?_, fun hx ↦ ⟨⟨x, Y.2 hx⟩, hx, rfl⟩⟩
    rintro ⟨k, hk, rfl⟩
    exact hk)
  map_mul' X₁ X₂ := Subtype.ext (ReducedFinPowerMonoid.ext fun x ↦ by
    change x ∈ Subtype.val '' ((X₁ * X₂ : ReducedFinPowerMonoid K) : Set K) ↔
      x ∈ Subtype.val '' (X₁ : Set K) * Subtype.val '' (X₂ : Set K)
    simp only [Set.mem_image, Set.mem_mul]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(a : H), ⟨a, ha, rfl⟩, (b : H), ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, rfl⟩)

/-- **Theorem 4.1(ii)**: For every submonoid $K \le H$, $\mathcal{P}_{\mathrm{fin},1}(K)$ is a
divisor-closed submonoid of $\mathcal{P}_{\mathrm{fin},1}(H)$. -/
theorem reducedFinPowerMonoidSubmonoid_isDivisorClosed (K : Submonoid H) :
    IsDivisorClosed (reducedFinPowerMonoidSubmonoid K) := by
  intro Y hY X hdvd
  exact (reducedFinPowerMonoid_subset_of_twoSidedDvd hdvd).trans hY

end Theorem41

/-! ### Theorem 4.2 (`thm:divisor-closedness`) -/

section Theorem42

variable {H : Type*} [Monoid H]

/-- **Theorem 4.2(i), part 1**: An element $X \in \mathcal{P}_{\mathrm{fin},\times}(H)$ is a
unit if and only if $X = \{u\}$ for some $u \in H^\times$. -/
theorem isUnit_restrictedFinPowerMonoid_iff {X : RestrictedFinPowerMonoid H} :
    IsUnit X ↔ ∃ u : Hˣ, X = RestrictedFinPowerMonoid.pairUnit u (u : H) := by
  constructor
  · rintro ⟨U, rfl⟩
    have hcard : (U.val : Set H).ncard = 1 := by
      have h1 := restrictedFinPowerMonoid_ncard_le_ncard_mul U.val U.inv
      rw [U.val_inv, RestrictedFinPowerMonoid.coe_one, Set.ncard_singleton] at h1
      have hpos : 1 ≤ (U.val : Set H).ncard :=
        (Set.ncard_pos U.val.coe_finite).mpr U.val.coe_nonempty
      have := le_max_left (U.val : Set H).ncard (U.inv : Set H).ncard
      omega
    obtain ⟨u, huX, hu⟩ := U.val.exists_isUnit
    obtain ⟨u', rfl⟩ := hu
    refine ⟨u', RestrictedFinPowerMonoid.ext fun x ↦ ?_⟩
    rw [RestrictedFinPowerMonoid.mem_pairUnit_iff, or_self]
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
    have hu_eq : (u' : H) = a := by
      have : (u' : H) ∈ ({a} : Set H) := ha ▸ huX
      exact Set.mem_singleton_iff.mp this
    subst hu_eq
    change x ∈ (U.val : Set H) ↔ x = (u' : H)
    rw [ha, Set.mem_singleton_iff]
  · rintro ⟨u, rfl⟩
    refine ⟨⟨RestrictedFinPowerMonoid.pairUnit u (u : H),
      RestrictedFinPowerMonoid.pairUnit u⁻¹ ((u⁻¹ : Hˣ) : H), ?_, ?_⟩, rfl⟩
    · apply RestrictedFinPowerMonoid.ext
      intro x
      simp [RestrictedFinPowerMonoid.mem_mul, RestrictedFinPowerMonoid.mem_pairUnit_iff]
      tauto
    · apply RestrictedFinPowerMonoid.ext
      intro x
      simp [RestrictedFinPowerMonoid.mem_mul, RestrictedFinPowerMonoid.mem_pairUnit_iff]
      tauto

/-- **Theorem 4.2(i), part 2**: An element $X \in \mathcal{P}_{\mathrm{fin}}(H)$ is a unit if and
only if $X = \{u\}$ for some $u \in H^\times$. -/
theorem isUnit_finPowerSemigroup_iff {X : FinPowerSemigroup H} :
    IsUnit X ↔ ∃ u : Hˣ, X = FinPowerSemigroup.singleton (u : H) := by
  constructor
  · rintro ⟨U, rfl⟩
    have hmul : (U.val : Set H) * (U.inv : Set H) = {1} :=
      congrArg Subtype.val U.val_inv
    have h1mem : (1 : H) ∈ (U.val : Set H) * (U.inv : Set H) := by
      rw [hmul]
      exact Set.mem_singleton 1
    obtain ⟨u, huX, v, hvY, huv⟩ := Set.mem_mul.mp h1mem
    have hmul2 : (U.inv : Set H) * (U.val : Set H) = {1} :=
      congrArg Subtype.val U.inv_val
    have h1mem2 : (1 : H) ∈ (U.inv : Set H) * (U.val : Set H) := by
      rw [hmul2]
      exact Set.mem_singleton 1
    obtain ⟨v', hv'Y, _, _, _⟩ := Set.mem_mul.mp h1mem2
    have hv'u : v' * u = 1 :=
      Set.mem_singleton_iff.mp (hmul2 ▸ Set.mul_mem_mul hv'Y huX)
    have hvv' : v' = v := by
      calc v' = v' * (u * v) := by rw [huv, mul_one]
        _ = (v' * u) * v := by rw [mul_assoc]
        _ = v := by rw [hv'u, one_mul]
    have hvu : v * u = 1 := hvv' ▸ hv'u
    let uUnit : Hˣ := ⟨u, v, huv, hvu⟩
    refine ⟨uUnit, SetLike.coe_injective ?_⟩
    apply Set.Subset.antisymm
    · intro x hx
      have hxv : x * v = 1 :=
        Set.mem_singleton_iff.mp (hmul ▸ Set.mul_mem_mul hx hvY)
      rw [FinPowerSemigroup.coe_singleton, Set.mem_singleton_iff]
      calc x = x * (v * u) := by rw [hvu, mul_one]
        _ = (x * v) * u := by rw [mul_assoc]
        _ = u := by rw [hxv, one_mul]
    · exact Set.singleton_subset_iff.mpr huX
  · rintro ⟨u, rfl⟩
    refine ⟨⟨FinPowerSemigroup.singleton (u : H),
      FinPowerSemigroup.singleton ((u⁻¹ : Hˣ) : H), ?_, ?_⟩, rfl⟩
    · apply SetLike.coe_injective
      ext x
      simp
    · apply SetLike.coe_injective
      ext x
      simp

variable (H)

/-- The canonical image submonoid of $\mathcal{P}_{\mathrm{fin},\times}(H)$ inside
$\mathcal{P}_{\mathrm{fin}}(H)$. -/
def restrictedFinPowerMonoidSubmonoid : Submonoid (FinPowerSemigroup H) where
  carrier := {X : FinPowerSemigroup H | ∃ x ∈ X, IsUnit x}
  one_mem' := ⟨1, Set.mem_singleton 1, isUnit_one⟩
  mul_mem' := by
    rintro X Y ⟨u, huX, hu⟩ ⟨v, hvY, hv⟩
    exact ⟨u * v, FinPowerSemigroup.mem_mul.mpr ⟨u, huX, v, hvY, rfl⟩, hu.mul hv⟩

/-- Canonical monoid isomorphism $\mathcal{P}_{\mathrm{fin},\times}(H) \simeq^*
\text{restrictedFinPowerMonoidSubmonoid } H$. -/
def restrictedFinPowerMonoidSubmonoidEquiv :
    RestrictedFinPowerMonoid H ≃* restrictedFinPowerMonoidSubmonoid H where
  toFun X := ⟨RestrictedFinPowerMonoid.toFinPowerSemigroup X, X.exists_isUnit⟩
  invFun Y := ⟨(Y.1 : Set H), Y.1.coe_finite, Y.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl

variable {H}

/-- **Theorem 4.2(ii)**: $\mathcal{P}_{\mathrm{fin},\times}(H)$ is divisor-closed in
$\mathcal{P}_{\mathrm{fin}}(H)$ if and only if $H$ is Dedekind-finite. -/
theorem restrictedFinPowerMonoid_isDivisorClosed_iff :
    IsDivisorClosed (restrictedFinPowerMonoidSubmonoid H) ↔ IsDedekindFiniteMonoid H := by
  constructor
  · intro hclosed
    refine ⟨fun {a b} hab ↦ ?_⟩
    have hdvd : TwoSidedDvd (FinPowerSemigroup H) (FinPowerSemigroup.singleton a)
        (FinPowerSemigroup.singleton (1 : H)) := by
      refine ⟨FinPowerSemigroup.singleton 1, FinPowerSemigroup.singleton b,
        SetLike.coe_injective ?_⟩
      ext z
      simp [hab]
    obtain ⟨x, hx, hxUnit⟩ :=
      hclosed (FinPowerSemigroup.singleton (1 : H)) ⟨1, Set.mem_singleton 1, isUnit_one⟩
        (FinPowerSemigroup.singleton a) hdvd
    rw [FinPowerSemigroup.mem_singleton_iff] at hx
    obtain ⟨u', hu'⟩ := hxUnit
    have ha : (u' : H) = a := hu'.trans hx
    exact u'.mul_right_inj.mp (by rw [ha, ← mul_assoc, hab, one_mul, mul_one])
  · intro _ Y ⟨u, huY, hu⟩ X ⟨A, B, hY⟩
    have hu_mem : u ∈ A * X * B := by
      rw [← hY]
      exact huY
    obtain ⟨_, ⟨a, haA, x, hxX, rfl⟩, b, hbB, habx⟩ := FinPowerSemigroup.mem_mul.mp hu_mem
    have hu' : IsUnit ((a * x) * b) := habx ▸ hu
    have hax : IsUnit (a * x) := isUnit_of_mul_isUnit_left hu'
    have hx : IsUnit x := isUnit_of_mul_isUnit_right hax
    exact ⟨x, hxX, hx⟩

variable (H)

/-- **Theorem 4.2(iii), part 1**: $\mathcal{P}_{\mathrm{fin},\times}(H)$ is always
Dedekind-finite. -/
theorem restrictedFinPowerMonoid_isDedekindFiniteMonoid :
    IsDedekindFiniteMonoid (RestrictedFinPowerMonoid H) := by
  refine ⟨fun {X Y} hXY ↦ ?_⟩
  have h1 := restrictedFinPowerMonoid_ncard_le_ncard_mul X Y
  rw [hXY, RestrictedFinPowerMonoid.coe_one, Set.ncard_singleton] at h1
  have hpos : 1 ≤ (X : Set H).ncard :=
    (Set.ncard_pos X.coe_finite).mpr X.coe_nonempty
  have hle : (X : Set H).ncard ≤ 1 := (le_max_left _ _).trans h1
  obtain ⟨u, huX, hu⟩ := X.exists_isUnit
  obtain ⟨u', rfl⟩ := hu
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (by omega : (X : Set H).ncard = 1)
  have hua : (u' : H) = a := Set.mem_singleton_iff.mp (ha ▸ huX)
  subst hua
  have hXeq : X = RestrictedFinPowerMonoid.pairUnit u' (u' : H) := by
    apply RestrictedFinPowerMonoid.ext
    intro x
    rw [RestrictedFinPowerMonoid.mem_pairUnit_iff, or_self]
    change x ∈ (X : Set H) ↔ x = (u' : H)
    rw [ha, Set.mem_singleton_iff]
  have hXunit : IsUnit X := isUnit_restrictedFinPowerMonoid_iff.mpr ⟨u', hXeq⟩
  obtain ⟨U, hU⟩ := hXunit
  have hUX1 : U.val * Y = 1 := by
    rw [hU]
    exact hXY
  have hYinv : Y = U.inv := by
    calc Y = (U.inv * U.val) * Y := by rw [U.inv_val, one_mul]
      _ = U.inv * (U.val * Y) := by rw [mul_assoc]
      _ = U.inv := by rw [hUX1, mul_one]
  rw [hYinv, ← hU, U.inv_val]

variable {H}

/-- **Theorem 4.2(iii), part 2**: $\mathcal{P}_{\mathrm{fin}}(H)$ is Dedekind-finite if and
only if $H$ is Dedekind-finite. -/
theorem finPowerSemigroup_isDedekindFiniteMonoid_iff :
    IsDedekindFiniteMonoid (FinPowerSemigroup H) ↔ IsDedekindFiniteMonoid H := by
  constructor
  · intro hDF
    refine ⟨fun {a b} hab ↦ ?_⟩
    have h1 : FinPowerSemigroup.singleton a * FinPowerSemigroup.singleton b = 1 :=
      SetLike.coe_injective (by ext z; simp [hab])
    have h2 : FinPowerSemigroup.singleton (b * a) = FinPowerSemigroup.singleton 1 := by
      rw [← FinPowerSemigroup.singleton_mul_singleton]
      exact hDF.mul_eq_one_symm h1
    exact FinPowerSemigroup.singleton_inj.mp h2
  · intro _
    refine ⟨fun {X Y} hXY ↦ ?_⟩
    have h1mem : (1 : H) ∈ X * Y := by
      rw [hXY]
      exact Set.mem_singleton 1
    obtain ⟨x, hxX, y, hyY, hxy⟩ := FinPowerSemigroup.mem_mul.mp h1mem
    have hxUnit : IsUnit x := isUnit_of_mul_isUnit_left (hxy ▸ isUnit_one)
    have hyUnit : IsUnit y := isUnit_of_mul_isUnit_right (hxy ▸ isUnit_one)
    let X' : RestrictedFinPowerMonoid H := ⟨(X : Set H), X.coe_finite, ⟨x, hxX, hxUnit⟩⟩
    let Y' : RestrictedFinPowerMonoid H := ⟨(Y : Set H), Y.coe_finite, ⟨y, hyY, hyUnit⟩⟩
    have hX'Y' : X' * Y' = 1 :=
      RestrictedFinPowerMonoid.ext fun z ↦ SetLike.ext_iff.mp hXY z
    have hDF' := restrictedFinPowerMonoid_isDedekindFiniteMonoid H
    have hY'X' : Y' * X' = 1 := hDF'.mul_eq_one_symm hX'Y'
    exact SetLike.coe_injective (congrArg Subtype.val hY'X')

variable (H)

/-- **Theorem 4.2(iv), ACCP**: $\mathcal{P}_{\mathrm{fin},\times}(H)$ satisfies the ascending chain
condition on principal two-sided ideals. -/
theorem restrictedFinPowerMonoid_isACCPTwoSidedMonoid :
    IsACCPTwoSidedMonoid (RestrictedFinPowerMonoid H) := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  have hlt : ∀ n : ℕ, (f (n + 1) : Set H).ncard < (f n : Set H).ncard := by
    intro n
    obtain ⟨⟨S, T, hST⟩, hnot⟩ := hf n
    obtain ⟨u, huS, hu⟩ := S.exists_isUnit
    obtain ⟨v, hvT, hv⟩ := T.exists_isUnit
    obtain ⟨u', rfl⟩ := hu
    obtain ⟨v', rfl⟩ := hv
    have hsub : (RestrictedFinPowerMonoid.unitMul u' v' (f (n + 1)) : Set H) ⊆ (f n : Set H) := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := RestrictedFinPowerMonoid.mem_unitMul_iff.mp hz
      rw [hST]
      exact RestrictedFinPowerMonoid.mem_mul.mpr
        ⟨(u' : H) * x, RestrictedFinPowerMonoid.mem_mul.mpr ⟨(u' : H), huS, x, hx, rfl⟩,
          (v' : H), hvT, rfl⟩
    have hne : (RestrictedFinPowerMonoid.unitMul u' v' (f (n + 1)) : Set H) ≠ (f n : Set H) := by
      intro heq
      apply hnot
      have heq' : RestrictedFinPowerMonoid.unitMul u' v' (f (n + 1)) = f n :=
        SetLike.coe_injective heq
      refine ⟨RestrictedFinPowerMonoid.pairUnit u'⁻¹ ((u'⁻¹ : Hˣ) : H),
        RestrictedFinPowerMonoid.pairUnit v'⁻¹ ((v'⁻¹ : Hˣ) : H), ?_⟩
      rw [← RestrictedFinPowerMonoid.unitMul_eq_mul, ← heq',
        RestrictedFinPowerMonoid.unitMul_inv_cancel]
    have hlt' := Set.ncard_lt_ncard (ssubset_of_subset_of_ne hsub hne) (f n).coe_finite
    rwa [RestrictedFinPowerMonoid.ncard_unitMul] at hlt'
  have hle : ∀ n : ℕ, (f n : Set H).ncard + n ≤ (f 0 : Set H).ncard := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hlt n
      omega
  have := hle ((f 0 : Set H).ncard + 1)
  omega

/-- **Theorem 4.2(iv), factorability**: $\mathcal{P}_{\mathrm{fin},\times}(H)$ is factorable. -/
theorem restrictedFinPowerMonoid_isFactorableMonoid :
    IsFactorableMonoid (RestrictedFinPowerMonoid H) :=
  IsFactorableMonoid.of_isDedekindFiniteMonoid_of_accpTwoSided
    (restrictedFinPowerMonoid_isACCPTwoSidedMonoid H)

end Theorem42

/-! ### Proposition 4.3 (`prop:cancellativity`) -/

section Proposition43

variable (H : Type*) [Monoid H]

/-- **Proposition 4.3 (`prop:cancellativity`)**: $H$ is trivial if and only if
$\mathcal{P}_{\mathrm{fin}}(H)$ (equivalently $\mathcal{P}_{\mathrm{fin},\times}(H)$,
equivalently $\mathcal{P}_{\mathrm{fin},1}(H)$) is cancellative. -/
theorem cancellativity_tfae :
    List.TFAE
      [Subsingleton H,
       IsCancelMul (FinPowerSemigroup H),
       IsCancelMul (RestrictedFinPowerMonoid H),
       IsCancelMul (ReducedFinPowerMonoid H)] := by
  tfae_have 1 → 2 := by
    intro _
    have hsubP : Subsingleton (FinPowerSemigroup H) := by
      refine ⟨fun X Y ↦ SetLike.coe_injective ?_⟩
      obtain ⟨x, hx⟩ := X.coe_nonempty
      obtain ⟨y, hy⟩ := Y.coe_nonempty
      have hX : (X : Set H) = Set.univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim z x ▸ hx
      have hY : (Y : Set H) = Set.univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim z y ▸ hy
      rw [hX, hY]
    have : IsLeftCancelMul (FinPowerSemigroup H) := ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
    have : IsRightCancelMul (FinPowerSemigroup H) := ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
    exact ⟨⟩
  tfae_have 2 → 3 := by
    intro _
    have : IsLeftCancelMul (RestrictedFinPowerMonoid H) :=
      ⟨fun X Y Z h ↦ by
        have h' : RestrictedFinPowerMonoid.toFinPowerSemigroup X *
            RestrictedFinPowerMonoid.toFinPowerSemigroup Y =
          RestrictedFinPowerMonoid.toFinPowerSemigroup X *
            RestrictedFinPowerMonoid.toFinPowerSemigroup Z :=
          congrArg RestrictedFinPowerMonoid.toFinPowerSemigroup h
        exact RestrictedFinPowerMonoid.toFinPowerSemigroup_injective (mul_left_cancel h')⟩
    have : IsRightCancelMul (RestrictedFinPowerMonoid H) :=
      ⟨fun X Y Z h ↦ by
        have h' : RestrictedFinPowerMonoid.toFinPowerSemigroup Y *
            RestrictedFinPowerMonoid.toFinPowerSemigroup X =
          RestrictedFinPowerMonoid.toFinPowerSemigroup Z *
            RestrictedFinPowerMonoid.toFinPowerSemigroup X :=
          congrArg RestrictedFinPowerMonoid.toFinPowerSemigroup h
        exact RestrictedFinPowerMonoid.toFinPowerSemigroup_injective (mul_right_cancel h')⟩
    exact ⟨⟩
  tfae_have 3 → 4 := by
    intro _
    have : IsLeftCancelMul (ReducedFinPowerMonoid H) :=
      ⟨fun X Y Z h ↦ by
        have h' : RestrictedFinPowerMonoid.ofReducedFinPowerMonoid X *
            RestrictedFinPowerMonoid.ofReducedFinPowerMonoid Y =
          RestrictedFinPowerMonoid.ofReducedFinPowerMonoid X *
            RestrictedFinPowerMonoid.ofReducedFinPowerMonoid Z :=
          congrArg RestrictedFinPowerMonoid.ofReducedFinPowerMonoid h
        exact RestrictedFinPowerMonoid.ofReducedFinPowerMonoid_injective (mul_left_cancel h')⟩
    have : IsRightCancelMul (ReducedFinPowerMonoid H) :=
      ⟨fun X Y Z h ↦ by
        have h' : RestrictedFinPowerMonoid.ofReducedFinPowerMonoid Y *
            RestrictedFinPowerMonoid.ofReducedFinPowerMonoid X =
          RestrictedFinPowerMonoid.ofReducedFinPowerMonoid Z *
            RestrictedFinPowerMonoid.ofReducedFinPowerMonoid X :=
          congrArg RestrictedFinPowerMonoid.ofReducedFinPowerMonoid h
        exact RestrictedFinPowerMonoid.ofReducedFinPowerMonoid_injective (mul_right_cancel h')⟩
    exact ⟨⟩
  tfae_have 4 → 1 := by
    intro _
    refine ⟨fun a b ↦ ?_⟩
    suffices h1 : ∀ w : H, w = 1 by rw [h1 a, h1 b]
    intro w
    by_contra hw
    let A := ReducedFinPowerMonoid.pair w
    by_cases hw2 : w ^ 2 = 1 ∨ w ^ 2 = w
    · have hA2 : A * A = A := by
        apply ReducedFinPowerMonoid.ext
        intro z
        simp only [A, ReducedFinPowerMonoid.mem_mul, ReducedFinPowerMonoid.mem_pair_iff]
        constructor
        · rintro ⟨u, hu, v, hv, rfl⟩
          rcases hu with hu1 | huw <;> rcases hv with hv1 | hvw
          · exact Or.inl (by simp [hu1, hv1])
          · exact Or.inr (by simp [hu1, hvw])
          · exact Or.inr (by simp [huw, hv1])
          · rcases hw2 with h1 | hidem
            · exact Or.inl (by rw [huw, hvw, ← sq, h1])
            · exact Or.inr (by rw [huw, hvw, ← sq, hidem])
        · rintro (hz1 | hzw)
          · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp [hz1]⟩
          · exact ⟨1, Or.inl rfl, w, Or.inr rfl, by simp [hzw]⟩
      have hA1 : A = 1 := mul_right_cancel (hA2.trans (one_mul A).symm)
      exact hw (ReducedFinPowerMonoid.pair_eq_one_iff.mp hA1)
    · push Not at hw2
      let B := ReducedFinPowerMonoid.pair (w ^ 2)
      have hcube : A * (A * A) = A * B := by
        apply ReducedFinPowerMonoid.ext
        intro z
        simp only [A, B, ReducedFinPowerMonoid.mem_mul, ReducedFinPowerMonoid.mem_pair_iff, sq]
        constructor
        · rintro ⟨u, hu, _, ⟨v, hv, t, ht, rfl⟩, rfl⟩
          rcases hu with hu1 | huw <;> rcases hv with hv1 | hvw <;> rcases ht with ht1 | htw
          · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, by simp [hu1, hv1, ht1]⟩
          · exact ⟨w, Or.inr rfl, 1, Or.inl rfl, by simp [hu1, hv1, htw]⟩
          · exact ⟨w, Or.inr rfl, 1, Or.inl rfl, by simp [hu1, hvw, ht1]⟩
          · exact ⟨1, Or.inl rfl, w * w, Or.inr rfl, by simp [hu1, hvw, htw]⟩
          · exact ⟨w, Or.inr rfl, 1, Or.inl rfl, by simp [huw, hv1, ht1]⟩
          · exact ⟨1, Or.inl rfl, w * w, Or.inr rfl, by simp [huw, hv1, htw]⟩
          · exact ⟨1, Or.inl rfl, w * w, Or.inr rfl, by simp [huw, hvw, ht1]⟩
          · exact ⟨w, Or.inr rfl, w * w, Or.inr rfl, by simp [huw, hvw, htw]⟩
        · rintro ⟨u, hu, v, hv, rfl⟩
          rcases hu with hu1 | huw <;> rcases hv with hv1 | hvw
          · exact ⟨1, Or.inl rfl, 1 * 1, ⟨1, Or.inl rfl, 1, Or.inl rfl, rfl⟩, by simp [hu1, hv1]⟩
          · exact ⟨w, Or.inr rfl, w * 1, ⟨w, Or.inr rfl, 1, Or.inl rfl, rfl⟩, by simp [hu1, hvw]⟩
          · exact ⟨w, Or.inr rfl, 1 * 1, ⟨1, Or.inl rfl, 1, Or.inl rfl, rfl⟩, by simp [huw, hv1]⟩
          · exact ⟨w, Or.inr rfl, w * w, ⟨w, Or.inr rfl, w, Or.inr rfl, rfl⟩, by simp [huw, hvw]⟩
      have hAA_B : A * A = B := mul_left_cancel hcube
      have hwmem : w ∈ B := by
        rw [← hAA_B]
        exact ReducedFinPowerMonoid.mem_mul.mpr
          ⟨w, ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inr rfl),
           1, ReducedFinPowerMonoid.mem_pair_iff.mpr (Or.inl rfl), mul_one w⟩
      rcases ReducedFinPowerMonoid.mem_pair_iff.mp hwmem with hw1 | hww2
      · exact hw hw1
      · exact hw2.2 hww2.symm
  tfae_finish

end Proposition43

end Papers.arxiv_2602_15754
