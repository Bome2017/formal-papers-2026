module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mayeux, "Existence of an infinite family
   of substrates satisfying all the postulates of integrated information theory, exclusion
   included, with arbitrarily large integrated information", arXiv:2610.02219 (v1),
   https://arxiv.org/abs/2610.02219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.IntrinsicDifference
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic

/-!
# The Window-3 Cyclic Substrate

Formalization of the window-$3$ cyclic binary substrate $\mathscr{A}_N$ on $\mathbb{Z}/N\mathbb{Z}$
and its fundamental algebraic, bijectivity, and rotational symmetry properties from Section 3
(`def:ring` and `lem:ring-basic`) of A. Mayeux, *Existence of an infinite family of substrates
satisfying all the postulates of integrated information theory, exclusion included, with arbitrarily
large integrated information* (arXiv:2610.02219v1).

## Main declarations

- `Papers.arxiv_2610_02219.State`: Binary configuration space
  $\Omega_N = \{0,1\}^{\mathbb{Z}/N\mathbb{Z}}$.
- `Papers.arxiv_2610_02219.allOnes`: The all-ones state $\mathbf{1} \in \Omega_N$.
- `Papers.arxiv_2610_02219.circStep`: The global transition map
  $(F_N s)_z = s_z \oplus s_{z+1} \oplus s_{z+2}$.
- `Papers.arxiv_2610_02219.circNet`: The deterministic binary substrate $\mathscr{A}_N$.
- `Papers.arxiv_2610_02219.circWindow`: The three-unit input window $W_z = \{z, z+1, z+2\}$.
- `Papers.arxiv_2610_02219.arcAt`: Contiguous cyclic arcs $\{a, a+1, \dots, a+L-1\}$ of length
  parameter $L$.
- `Papers.arxiv_2610_02219.circLinMap`: The $\mathbb{F}_2$-linear circulant operator
  $I + P + P^2$.
- `Papers.arxiv_2610_02219.circStep_linear`: $\mathbb{F}_2$-linearity of `circStep N` under
  `piBoolZModEquiv`.
- `Papers.arxiv_2610_02219.circStep_bijective_iff`: Bijectivity criterion
  `Function.Bijective (circStep N) ↔ ¬ (3 ∣ N)` for $N \ge 3$.
- `Papers.arxiv_2610_02219.circStep_allOnes`: Fixed-point property
  `circStep N (allOnes N) = allOnes N`.
- `Papers.arxiv_2610_02219.rotShift`: Cyclic rotation equivalence $z \mapsto z + k$ on
  $\mathbb{Z}/N\mathbb{Z}$, with equivariance lemmas `circStep_comp_rotShift` and
  `arcAt_image_rotShift`.
-/

@[expose] public section

namespace Papers.arxiv_2610_02219

/-! ### 1. States, Transition Rule, Substrate, Windows, and Arcs -/

/-- Binary state space $\Omega_N = \{0, 1\}^{\mathbb{Z}/N\mathbb{Z}}$ of the cyclic substrate. -/
abbrev State (N : ℕ) := ZMod N → Bool

/-- The all-ones state $\mathbf{1} \in \Omega_N$ assigning `true` to every unit. -/
def allOnes (N : ℕ) : State N := fun _ ↦ true

/-- Definitional unfolding of `allOnes`. -/
theorem allOnes_def (N : ℕ) : allOnes N = fun _ ↦ true := rfl

/-- Coordinatewise evaluation of `allOnes`. -/
@[simp, grind =]
theorem allOnes_apply (N : ℕ) (z : ZMod N) : allOnes N z = true := rfl

/-- Global deterministic transition map $(F_N s)_z = s_z \oplus s_{z+1} \oplus s_{z+2}$ on
$\Omega_N$. -/
def circStep (N : ℕ) (s : State N) : State N :=
  fun z ↦ xor (s z) (xor (s (z + 1)) (s (z + 2)))

/-- Definitional unfolding of `circStep`. -/
theorem circStep_def (N : ℕ) (s : State N) :
    circStep N s = fun z ↦ xor (s z) (xor (s (z + 1)) (s (z + 2))) := rfl

/-- Coordinatewise evaluation of `circStep`. -/
@[simp, grind =]
theorem circStep_apply (N : ℕ) (s : State N) (z : ZMod N) :
    circStep N s z = xor (s z) (xor (s (z + 1)) (s (z + 2))) := rfl

/-- The deterministic window-$3$ cyclic binary substrate $\mathscr{A}_N$ on
$\mathbb{Z}/N\mathbb{Z}$. -/
def circNet (N : ℕ) : InformationTheory.BinarySubstrate (ZMod N) :=
  InformationTheory.BinarySubstrate.ofDeterministic (circStep N)

/-- Definitional unfolding of `circNet`. -/
theorem circNet_def (N : ℕ) :
    circNet N = InformationTheory.BinarySubstrate.ofDeterministic (circStep N) := rfl

/-- Activation probability matrix entry of `circNet N`. -/
@[simp, grind =]
theorem tpm_circNet (N : ℕ) (z : ZMod N) (s : State N) :
    (circNet N).tpm z s = if circStep N s z then 1 else 0 := rfl

/-- Single-unit transition probability in `circNet N`. -/
@[simp, grind =]
theorem unitProb_circNet (N : ℕ) (z : ZMod N) (s : State N) (b : Bool) :
    (circNet N).unitProb z s b = if circStep N s z = b then 1 else 0 :=
  InformationTheory.BinarySubstrate.unitProb_ofDeterministic (circStep N) z s b

/-- Joint transition probability over a target subset `Y` in `circNet N`. -/
theorem jointProb_circNet (N : ℕ) (Y : Finset (ZMod N)) (s y : State N) :
    (circNet N).jointProb Y s y = if ∀ j ∈ Y, circStep N s j = y j then 1 else 0 := by
  rw [circNet_def, InformationTheory.BinarySubstrate.jointProb_ofDeterministic]

/-- The three-unit reading window $W_z = \{z, z + 1, z + 2\}$ of unit $z$ in
$\mathbb{Z}/N\mathbb{Z}$. -/
def circWindow (N : ℕ) (z : ZMod N) : Finset (ZMod N) := {z, z + 1, z + 2}

/-- Definitional unfolding of `circWindow`. -/
theorem circWindow_def (N : ℕ) (z : ZMod N) :
    circWindow N z = {z, z + 1, z + 2} := rfl

/-- Membership characterization for `circWindow`. -/
@[simp, grind =]
theorem mem_circWindow_iff (N : ℕ) (z w : ZMod N) :
    w ∈ circWindow N z ↔ w = z ∨ w = z + 1 ∨ w = z + 2 := by
  simp [circWindow_def]

/-- `circStep N s z` depends only on the values of `s` inside `circWindow N z`. -/
theorem circStep_congr_window (N : ℕ) {s₁ s₂ : State N} {z : ZMod N}
    (h : ∀ w ∈ circWindow N z, s₁ w = s₂ w) :
    circStep N s₁ z = circStep N s₂ z := by
  have hz : s₁ z = s₂ z := h z (by simp)
  have hz1 : s₁ (z + 1) = s₂ (z + 1) := h (z + 1) (by simp)
  have hz2 : s₁ (z + 2) = s₂ (z + 2) := h (z + 2) (by simp)
  simp only [circStep_apply, hz, hz1, hz2]

/-- Contiguous cyclic arc $\{a, a + 1, \dots, a + L - 1\} \subseteq \mathbb{Z}/N\mathbb{Z}$ of
length parameter $L$. -/
def arcAt (N : ℕ) (a : ZMod N) (L : ℕ) : Finset (ZMod N) :=
  (Finset.range L).image fun k : ℕ ↦ a + (k : ZMod N)

/-- Definitional unfolding of `arcAt`. -/
theorem arcAt_def (N : ℕ) (a : ZMod N) (L : ℕ) :
    arcAt N a L = (Finset.range L).image fun k : ℕ ↦ a + (k : ZMod N) := rfl

/-- An arc of length parameter `0` is empty. -/
@[simp, grind =]
theorem arcAt_zero (N : ℕ) (a : ZMod N) : arcAt N a 0 = ∅ := by
  simp [arcAt_def]

/-- Extending an arc by one step inserts `a + L`. -/
@[simp, grind =]
theorem arcAt_succ (N : ℕ) (a : ZMod N) (L : ℕ) :
    arcAt N a (L + 1) = insert (a + (L : ZMod N)) (arcAt N a L) := by
  simp [arcAt_def, Finset.range_add_one]

/-- Membership characterization for `arcAt`. -/
@[simp, grind =]
theorem mem_arcAt_iff (N : ℕ) (a z : ZMod N) (L : ℕ) :
    z ∈ arcAt N a L ↔ ∃ k < L, a + (k : ZMod N) = z := by
  simp [arcAt_def]

/-- Monotonicity of `arcAt` in the length parameter `L`. -/
theorem arcAt_mono (N : ℕ) (a : ZMod N) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    arcAt N a L₁ ⊆ arcAt N a L₂ := by
  intro z hz
  rw [mem_arcAt_iff] at hz ⊢
  obtain ⟨k, hk, rfl⟩ := hz
  exact ⟨k, lt_of_lt_of_le hk h, rfl⟩

/-- An arc of length parameter `L ≤ N` has cardinality exactly `L`. -/
theorem card_arcAt_of_le {N : ℕ} (a : ZMod N) {L : ℕ} (hL : L ≤ N) :
    (arcAt N a L).card = L := by
  rw [arcAt_def, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ h_eq
  rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
  have hcast : (k₁ : ZMod N) = (k₂ : ZMod N) := add_left_cancel h_eq
  rw [ZMod.natCast_eq_natCast_iff'] at hcast
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hk₁ hL), Nat.mod_eq_of_lt (lt_of_lt_of_le hk₂ hL)] at hcast

/-- Once `N ≤ L`, the arc `arcAt N a L` saturates to the entire cycle `Finset.univ`. -/
theorem arcAt_eq_univ_of_ge {N : ℕ} [NeZero N] (a : ZMod N) {L : ℕ} (hL : N ≤ L) :
    arcAt N a L = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro z
  rw [mem_arcAt_iff]
  refine ⟨(z - a).val, lt_of_lt_of_le (ZMod.val_lt (z - a)) hL, ?_⟩
  rw [ZMod.natCast_zmod_val, add_sub_cancel]

/-! ### 2. $\mathbb{F}_2$-Linearity, Bijectivity Criterion, and Fixed Point -/

/-- The $\mathbb{F}_2$-linear circulant operator $C = I + P + P^2$ on
$\mathbb{F}_2^{\mathbb{Z}/N\mathbb{Z}}$ given by $(Cv)_z = v_z + v_{z+1} + v_{z+2}$. -/
def circLinMap (N : ℕ) : (ZMod N → ZMod 2) →ₗ[ZMod 2] (ZMod N → ZMod 2) where
  toFun v z := v z + v (z + 1) + v (z + 2)
  map_add' u v := by
    ext z
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    ext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Definitional unfolding of `circLinMap`. -/
theorem circLinMap_def (N : ℕ) :
    circLinMap N =
      { toFun := fun v z ↦ v z + v (z + 1) + v (z + 2)
        map_add' := fun u v ↦ by
          ext z
          simp only [Pi.add_apply]
          ring
        map_smul' := fun c v ↦ by
          ext z
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring } := rfl

/-- Coordinatewise evaluation of `circLinMap`. -/
@[simp, grind =]
theorem circLinMap_apply (N : ℕ) (v : ZMod N → ZMod 2) (z : ZMod N) :
    circLinMap N v z = v z + v (z + 1) + v (z + 2) := rfl

private lemma boolZModEquiv_xor (a b : Bool) :
    InformationTheory.boolZModEquiv (xor a b) =
      InformationTheory.boolZModEquiv a + InformationTheory.boolZModEquiv b := by
  cases a <;> cases b <;> rfl

/-- Under `InformationTheory.piBoolZModEquiv`, the transition map `circStep N` corresponds to the
$\mathbb{F}_2$-linear operator `circLinMap N`. -/
theorem circStep_linear (N : ℕ) (s : State N) :
    InformationTheory.piBoolZModEquiv (ZMod N) (circStep N s) =
      circLinMap N (InformationTheory.piBoolZModEquiv (ZMod N) s) := by
  ext z
  rw [InformationTheory.piBoolZModEquiv_def, Equiv.piCongrRight_apply, Pi.map_apply,
    circStep_apply, boolZModEquiv_xor, boolZModEquiv_xor, circLinMap_apply,
    Equiv.piCongrRight_apply, Pi.map_apply,
    Equiv.piCongrRight_apply, Pi.map_apply, Equiv.piCongrRight_apply, Pi.map_apply, add_assoc]

private lemma ker_circLinMap_eq_bot_of_not_dvd {N : ℕ} [NeZero N] (h3 : ¬ (3 ∣ N)) :
    LinearMap.ker (circLinMap N) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hstep : ∀ z : ZMod N, v (z + 3) = v z := by
    intro z
    have h0 : v z + v (z + 1) + v (z + 2) = 0 := congrFun hv z
    have h1 : v (z + 1) + v (z + 2) + v (z + 3) = 0 := by
      have h1' : v (z + 1) + v (z + 1 + 1) + v (z + 1 + 2) = 0 := congrFun hv (z + 1)
      have hz2 : z + 1 + 1 = z + 2 := by ring
      have hz3 : z + 1 + 2 = z + 3 := by ring
      rwa [hz2, hz3] at h1'
    have hdiff : (v z + v (z + 1) + v (z + 2)) - (v (z + 1) + v (z + 2) + v (z + 3)) = 0 := by
      rw [h0, h1, sub_self]
    have hsub : v z - v (z + 3) = 0 := by
      calc v z - v (z + 3)
          = (v z + v (z + 1) + v (z + 2)) - (v (z + 1) + v (z + 2) + v (z + 3)) := by ring
        _ = 0 := hdiff
    exact (sub_eq_zero.1 hsub).symm
  have hmul3 : ∀ (m : ℕ) (z : ZMod N), v (z + (m : ZMod N) * 3) = v z := by
    intro m
    induction m with
    | zero =>
      intro z
      simp
    | succ m ih =>
      intro z
      have hcast : (((m + 1 : ℕ) : ZMod N)) * 3 = ((m : ZMod N) * 3) + 3 := by
        push_cast
        ring
      rw [hcast, ← add_assoc, hstep, ih]
  have hcop : Nat.Coprime 3 N := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 3 N).2 hcop
  rw [Nat.cast_ofNat] at hu
  have hconst : ∀ z : ZMod N, v z = v 0 := by
    intro z
    let w : ZMod N := z * (u⁻¹ : (ZMod N)ˣ)
    have hw : (w.val : ZMod N) * 3 = z := by
      rw [ZMod.natCast_zmod_val]
      dsimp [w]
      rw [← hu, mul_assoc, Units.inv_mul, mul_one]
    have h := hmul3 w.val 0
    rw [zero_add, hw] at h
    exact h
  have hv0 : v 0 = 0 := by
    have h0 : v 0 + v (0 + 1) + v (0 + 2) = 0 := congrFun hv 0
    rw [zero_add, zero_add, hconst 1, hconst 2] at h0
    generalize v 0 = x at h0 ⊢
    fin_cases x <;> first | rfl | exact absurd h0 (by decide)
  ext z
  rw [hconst z, hv0, Pi.zero_apply]

private lemma ker_circLinMap_ne_bot_of_dvd {N : ℕ} [NeZero N] (hN : 3 ≤ N) (h3 : 3 ∣ N) :
    LinearMap.ker (circLinMap N) ≠ ⊥ := by
  have : Fact (1 < N) := ⟨by omega⟩
  let v : ZMod N → ZMod 2 := fun z ↦ if z.val % 3 = 0 then 0 else 1
  have hv_mem : v ∈ LinearMap.ker (circLinMap N) := by
    rw [LinearMap.mem_ker]
    ext z
    simp only [circLinMap_apply, Pi.zero_apply]
    have h1 : (z + 1).val % 3 = (z.val + 1) % 3 := by
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_mod_of_dvd _ h3]
    have h2 : (z + 2).val % 3 = (z.val + 2) % 3 := by
      have h2_val : (2 : ZMod N).val = 2 := by
        rw [← Nat.cast_two, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < N)]
      rw [ZMod.val_add, h2_val, Nat.mod_mod_of_dvd _ h3]
    dsimp [v]
    rw [h1, h2]
    have hr : z.val % 3 < 3 := Nat.mod_lt z.val (by omega)
    rcases (by omega : z.val % 3 = 0 ∨ z.val % 3 = 1 ∨ z.val % 3 = 2) with h0 | h1' | h2'
    · have ha : (z.val + 1) % 3 = 1 := by omega
      have hb : (z.val + 2) % 3 = 2 := by omega
      rw [h0, ha, hb]
      simp
      rfl
    · have ha : (z.val + 1) % 3 = 2 := by omega
      have hb : (z.val + 2) % 3 = 0 := by omega
      rw [h1', ha, hb]
      simp
      rfl
    · have ha : (z.val + 1) % 3 = 0 := by omega
      have hb : (z.val + 2) % 3 = 1 := by omega
      rw [h2', ha, hb]
      simp
      rfl
  have hv_ne : v ≠ 0 := by
    intro hzero
    have h1 : v 1 = 0 := congrFun hzero 1
    dsimp [v] at h1
    rw [ZMod.val_one] at h1
    simp at h1
  intro hbot
  rw [hbot, Submodule.mem_bot] at hv_mem
  exact hv_ne hv_mem

/-- For $N \ge 3$, the global transition map `circStep N` is bijective if and only if
$3 \nmid N$. -/
theorem circStep_bijective_iff {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    Function.Bijective (circStep N) ↔ ¬ (3 ∣ N) := by
  let e := InformationTheory.piBoolZModEquiv (ZMod N)
  have hcomm : e ∘ circStep N = circLinMap N ∘ e := by
    ext s z
    exact congrFun (circStep_linear N s) z
  have hbij_lin : Function.Bijective (circStep N) ↔ Function.Bijective (circLinMap N) := by
    rw [← e.bijective.of_comp_iff', hcomm, e.bijective.of_comp_iff]
  rw [hbij_lin, ← Finite.injective_iff_bijective, ← LinearMap.ker_eq_bot]
  exact ⟨fun hbot h3 ↦ ker_circLinMap_ne_bot_of_dvd hN h3 hbot,
    ker_circLinMap_eq_bot_of_not_dvd⟩

/-- The all-ones state `allOnes N` is a fixed point of `circStep N`. -/
theorem circStep_allOnes (N : ℕ) : circStep N (allOnes N) = allOnes N := by
  ext z
  simp

/-! ### 3. Rotational Symmetry -/

/-- Cyclic rotation automorphism $z \mapsto z + k$ of $\mathbb{Z}/N\mathbb{Z}$. -/
def rotShift (N : ℕ) (k : ZMod N) : ZMod N ≃ ZMod N :=
  Equiv.addRight k

/-- Definitional unfolding of `rotShift`. -/
theorem rotShift_def (N : ℕ) (k : ZMod N) :
    rotShift N k = Equiv.addRight k := rfl

/-- Forward evaluation of `rotShift`. -/
@[simp, grind =]
theorem rotShift_apply (N : ℕ) (k z : ZMod N) :
    rotShift N k z = z + k := rfl

/-- Inverse evaluation of `rotShift`. -/
@[simp, grind =]
theorem rotShift_symm_apply (N : ℕ) (k z : ZMod N) :
    (rotShift N k).symm z = z - k := by
  simp [rotShift_def, sub_eq_add_neg]

/-- `circStep N` commutes with precomposition by the cyclic rotation `rotShift N k`. -/
theorem circStep_comp_rotShift (N : ℕ) (k : ZMod N) (s : State N) :
    circStep N (s ∘ rotShift N k) = (circStep N s) ∘ rotShift N k := by
  ext z
  simp only [Function.comp_apply, circStep_apply, rotShift_apply, add_right_comm]

/-- Translating an arc `arcAt N a L` by `rotShift N k` yields `arcAt N (a + k) L`. -/
theorem arcAt_image_rotShift (N : ℕ) (k a : ZMod N) (L : ℕ) :
    (arcAt N a L).image (rotShift N k) = arcAt N (a + k) L := by
  ext z
  simp only [Finset.mem_image, mem_arcAt_iff, rotShift_apply]
  constructor
  · rintro ⟨w, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨m, hm, by abel⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨a + (m : ZMod N), ⟨m, hm, rfl⟩, by abel⟩

end Papers.arxiv_2610_02219
