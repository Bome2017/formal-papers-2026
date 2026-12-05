module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Formenti and Supreeti Kamilya,
   "The Curious Case of Reversible Elementary Second Order Cellular Automaton 115",
   arXiv:2606.13159 (v1), https://arxiv.org/abs/2606.13159v1, EPTCS 445 (2026), pp. 95-103,
   doi:10.4204/EPTCS.445.12. Original paper copyright (c) 2026 Enrico Formenti and
   Supreeti Kamilya, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.CellularAutomaton.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Definitions for Elementary Higher-Order CA, RESOCA, and RESOCA 115

This module formalizes the foundational definitions from Sections 2 and 3 of Enrico Formenti and
Supreeti Kamilya, *The Curious Case of Reversible Elementary Second Order Cellular Automaton 115*
(`arXiv:2606.13159v1`, EPTCS 445, 2026):

- **Binary configurations**: `Papers.arxiv_2606_13159.BinConfig := ℤ → ZMod 2` and pairs
  `BinConfigPair := BinConfig × BinConfig`, using `ZMod 2` for $\{0, 1\}$ with modulo-2
  addition and `shiftConfig` / `shiftPair` for the spatial shift $\sigma^k$
  (matching `Dynamics.twoSidedShift` at $k = 1$).
- **Elementary Higher-Order Cellular Automata (EHOCA)** and **Elementary Cellular Automata (ECA)**
  with Wolfram numbering (`ecaLocalRule`, `ehocaGlobal`, `ecaGlobal`,
  `Papers.arxiv_2606_13159.rule115`).
- **Reversible Elementary Second Order Cellular Automata (RESOCA)** induced by an ECA rule
  (`resocaGlobal`, `resocaGlobalInv`, `resocaGlobalEquiv`,
  `resoca115`), together with explicit bijectivity (reversibility), shift commutation,
  and identification with `Dynamics.twoSidedCA 1` on `ZMod 2 × ZMod 2`.
- **Finite configurations and support bounds**: `Papers.arxiv_2606_13159.IsFiniteConfig`,
  `Papers.arxiv_2606_13159.IsFinitePair`, `Papers.arxiv_2606_13159.zeroConfig` ($\underline{0}$),
  `oneConfig` ($\underline{1}$), `unitConfig` ($\underline{u}$),
  support minimum/maximum/length, and non-background support for arbitrary time steps.
- **Periods and twin periods**: `IsPeriod`, `periodSet` ($\Pi$),
  `reducedPeriodSet` ($H$), `AreTwinPeriods`, and the background sequence
  `Papers.arxiv_2606_13159.bgBit` ($[0, 1, 0, 0, 1, 0, \dots]$).

## Main declarations

* `BinConfig`, `BinConfigPair`, `shiftConfig`,
  `shiftPair`, `zeroConfig`, `oneConfig`, `unitConfig`.
* `ecaLocalRule`, `rule115`, `resocaGlobal`,
  `resocaGlobalEquiv`, `resoca115`, `resoca115Equiv`.
* `IsFiniteConfig`, `IsFinitePair`, `bgBit`, `bgPair`,
  `nonBgSupport`, `nonBgMin`, `nonBgMax`.
* `IsPeriod`, `periodSet`, `reducedPeriodSet`,
  `Papers.arxiv_2606_13159.AreTwinPeriods`.

## Source correspondence

Corresponds to Sections 2 and 3 of `RESOCA115-revised.tex`
(`arXiv:2606.13159v1`):

- Section 2.1 (EHOCA, Equation `\label{eq:EHOCA-subset}`, finite configurations, $\underline{0}$,
  $\underline{u}$): `Papers.arxiv_2606_13159.ehocaGlobal`, `Papers.arxiv_2606_13159.resocaGlobal`,
  `resocaGlobalEquiv`, `IsFiniteConfig`, `IsFinitePair`,
  `zeroConfig`, `unitConfig`, `configMin`, `configMax`,
  `configLen`, `pairMin`, `pairMax`, `pairLen`.
- Section 2.2 (`\label{sec:ECA}`, Table `\label{table:rule115}`): `ecaLocalRule`,
  `ecaGlobal`, `rule115`, `rule115_table`.
- Section 3 (`\label{RESOCA115}`): `resoca115`, `bgBit`,
  `IsPeriod`, `periodSet`, `reducedPeriodSet`,
  `Papers.arxiv_2606_13159.AreTwinPeriods`.
-/

@[expose] public section

namespace Papers.arxiv_2606_13159

/-! ### Binary configurations and shifts -/

/-- A one-dimensional binary cellular automaton configuration
$c : \mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$. -/
abbrev BinConfig : Type := ℤ → ZMod 2

/-- A second-order binary configuration pair $(b, c) \in (\{0, 1\}^{\mathbb{Z}})^2$. -/
abbrev BinConfigPair : Type := BinConfig × BinConfig

/-- The all-zero configuration $\underline{0}$. -/
def zeroConfig : BinConfig := fun _ ↦ 0

/-- Definitional expansion of `zeroConfig`. -/
theorem zeroConfig_def : zeroConfig = fun _ ↦ 0 := rfl

/-- Evaluation of `zeroConfig`. -/
@[simp, grind =]
theorem zeroConfig_apply (i : ℤ) : zeroConfig i = 0 := rfl

/-- The all-one configuration $\underline{1}$. -/
def oneConfig : BinConfig := fun _ ↦ 1

/-- Definitional expansion of `oneConfig`. -/
theorem oneConfig_def : oneConfig = fun _ ↦ 1 := rfl

/-- Evaluation of `oneConfig`. -/
@[simp, grind =]
theorem oneConfig_apply (i : ℤ) : oneConfig i = 1 := rfl

/-- The impulse configuration $\underline{u}$ with $1$ at position $0$ and $0$ elsewhere. -/
def unitConfig : BinConfig := fun i ↦ if i = 0 then 1 else 0

/-- Definitional expansion of `unitConfig`. -/
theorem unitConfig_def : unitConfig = fun i ↦ if i = 0 then 1 else 0 := rfl

/-- Evaluation of `unitConfig`. -/
@[simp, grind =]
theorem unitConfig_apply (i : ℤ) : unitConfig i = if i = 0 then 1 else 0 := rfl

/-- `unitConfig` takes value `1` at `0`. -/
theorem unitConfig_zero : unitConfig 0 = 1 := rfl

/-- `unitConfig` takes value `0` away from `0`. -/
theorem unitConfig_of_ne_zero {i : ℤ} (hi : i ≠ 0) : unitConfig i = 0 := by
  simp [unitConfig_apply, hi]

/-- Spatial shift $\sigma^k(c)_i = c_{i+k}$ on binary configurations. -/
def shiftConfig (k : ℤ) (c : BinConfig) : BinConfig := fun i ↦ c (i + k)

/-- Definitional expansion of `shiftConfig`. -/
theorem shiftConfig_def (k : ℤ) (c : BinConfig) : shiftConfig k c = fun i ↦ c (i + k) := rfl

/-- Evaluation of `shiftConfig`. -/
@[simp, grind =]
theorem shiftConfig_apply (k : ℤ) (c : BinConfig) (i : ℤ) : shiftConfig k c i = c (i + k) := rfl

/-- `shiftConfig 1` acts as the unit left shift $c \mapsto (i \mapsto c(i + 1))$. -/
theorem shiftConfig_one_apply (c : BinConfig) (i : ℤ) :
    shiftConfig 1 c i = c (i + 1) := rfl

/-- `shiftConfig 0` is the identity. -/
@[simp]
theorem shiftConfig_zero (c : BinConfig) : shiftConfig 0 c = c := by
  funext i; simp [shiftConfig_apply]

/-- Composition of spatial shifts adds the shift amounts. -/
@[simp]
theorem shiftConfig_shiftConfig (k₁ k₂ : ℤ) (c : BinConfig) :
    shiftConfig k₁ (shiftConfig k₂ c) = shiftConfig (k₁ + k₂) c := by
  funext i; simp [shiftConfig_apply, add_assoc]

/-- `shiftConfig` is a bijection on `BinConfig`. -/
def shiftConfigEquiv (k : ℤ) : BinConfig ≃ BinConfig where
  toFun := shiftConfig k
  invFun := shiftConfig (-k)
  left_inv c := by funext i; simp [shiftConfig_apply]
  right_inv c := by funext i; simp [shiftConfig_apply]

/-- Forward application of `shiftConfigEquiv`. -/
@[simp]
theorem shiftConfigEquiv_apply (k : ℤ) (c : BinConfig) :
    shiftConfigEquiv k c = shiftConfig k c := rfl

/-- Inverse application of `shiftConfigEquiv`. -/
@[simp]
theorem shiftConfigEquiv_symm_apply (k : ℤ) (c : BinConfig) :
    (shiftConfigEquiv k).symm c = shiftConfig (-k) c := rfl

/-- Componentwise spatial shift $\sigma^k(b, c) = (\sigma^k b, \sigma^k c)$ on pairs. -/
def shiftPair (k : ℤ) (p : BinConfigPair) : BinConfigPair :=
  (shiftConfig k p.1, shiftConfig k p.2)

/-- Definitional expansion of `shiftPair`. -/
theorem shiftPair_def (k : ℤ) (p : BinConfigPair) :
    shiftPair k p = (shiftConfig k p.1, shiftConfig k p.2) := rfl

/-- First component of `shiftPair`. -/
@[simp, grind =]
theorem shiftPair_fst (k : ℤ) (p : BinConfigPair) : (shiftPair k p).1 = shiftConfig k p.1 := rfl

/-- Second component of `shiftPair`. -/
@[simp, grind =]
theorem shiftPair_snd (k : ℤ) (p : BinConfigPair) : (shiftPair k p).2 = shiftConfig k p.2 := rfl

/-- `shiftPair 0` is the identity. -/
@[simp]
theorem shiftPair_zero (p : BinConfigPair) : shiftPair 0 p = p := by
  ext i <;> simp

/-- Composition of pair shifts adds the shift amounts. -/
@[simp]
theorem shiftPair_shiftPair (k₁ k₂ : ℤ) (p : BinConfigPair) :
    shiftPair k₁ (shiftPair k₂ p) = shiftPair (k₁ + k₂) p := by
  ext i <;> simp [add_assoc]

/-- `shiftPair k` as an equivalence on `BinConfigPair`. -/
def shiftPairEquiv (k : ℤ) : BinConfigPair ≃ BinConfigPair where
  toFun := shiftPair k
  invFun := shiftPair (-k)
  left_inv p := by simp
  right_inv p := by simp

/-- Forward application of `shiftPairEquiv`. -/
@[simp]
theorem shiftPairEquiv_apply (k : ℤ) (p : BinConfigPair) :
    shiftPairEquiv k p = shiftPair k p := rfl

/-- Inverse application of `shiftPairEquiv`. -/
@[simp]
theorem shiftPairEquiv_symm_apply (k : ℤ) (p : BinConfigPair) :
    (shiftPairEquiv k).symm p = shiftPair (-k) p := rfl

/-! ### Elementary Cellular Automata (ECA) and Wolfram numbering -/

/-- The local rule $\delta_n : (\mathbb{Z}/2\mathbb{Z})^3 \to \mathbb{Z}/2\mathbb{Z}$ of the
elementary cellular automaton with Wolfram number $n \in \mathbb{N}$: the neighborhood $(d, e, f)$
indexes bit $4 d + 2 e + f$ of $n$. -/
def ecaLocalRule (n : ℕ) (d e f : ZMod 2) : ZMod 2 :=
  if n.testBit (4 * d.val + 2 * e.val + f.val) then 1 else 0

/-- Definitional expansion of `ecaLocalRule`. -/
theorem ecaLocalRule_def (n : ℕ) (d e f : ZMod 2) :
    ecaLocalRule n d e f = if n.testBit (4 * d.val + 2 * e.val + f.val) then 1 else 0 := rfl

private lemma bool_eq_of_ite_zmod2 {b₁ b₂ : Bool}
    (h : (if b₁ then (1 : ZMod 2) else 0) = if b₂ then 1 else 0) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> revert h <;> decide

/-- Wolfram numbering `n ↦ ecaLocalRule n` restricts to a bijection from `Fin 256` onto all $256$
local rules $(\mathbb{Z}/2\mathbb{Z})^3 \to \mathbb{Z}/2\mathbb{Z}$. -/
theorem ecaLocalRule_bijective_fin256 :
    Function.Bijective (fun n : Fin 256 ↦ ecaLocalRule n.1) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab ↦ ?_, by simp⟩
  have hbit : ∀ d e f : ZMod 2,
      a.1.testBit (4 * d.val + 2 * e.val + f.val) =
        b.1.testBit (4 * d.val + 2 * e.val + f.val) := by
    intro d e f
    have h : ecaLocalRule a.1 d e f = ecaLocalRule b.1 d e f :=
      congrFun (congrFun (congrFun hab d) e) f
    rw [ecaLocalRule_def, ecaLocalRule_def] at h
    exact bool_eq_of_ite_zmod2 h
  ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · interval_cases k
    · exact hbit 0 0 0
    · exact hbit 0 0 1
    · exact hbit 0 1 0
    · exact hbit 0 1 1
    · exact hbit 1 0 0
    · exact hbit 1 0 1
    · exact hbit 1 1 0
    · exact hbit 1 1 1
  · have ha : a.1 < 2 ^ k := lt_of_lt_of_le a.2 (by
      have h8 : (256 : ℕ) = 2 ^ 8 := by norm_num
      rw [h8]
      exact Nat.pow_le_pow_right (by omega) (by omega))
    have hb : b.1 < 2 ^ k := lt_of_lt_of_le b.2 (by
      have h8 : (256 : ℕ) = 2 ^ 8 := by norm_num
      rw [h8]
      exact Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]

/-- Global transition function $G_{\delta} : \{0, 1\}^{\mathbb{Z}} \to \{0, 1\}^{\mathbb{Z}}$ of
a radius-$1$ elementary cellular automaton, expressed via `Dynamics.twoSidedCA 1`. -/
def ecaGlobal (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) : BinConfig → BinConfig :=
  Dynamics.twoSidedCA 1 fun w ↦ δ (w 0) (w 1) (w 2)

/-- Definitional expansion of `ecaGlobal`. -/
theorem ecaGlobal_def (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) :
    ecaGlobal δ = Dynamics.twoSidedCA 1 (fun w ↦ δ (w 0) (w 1) (w 2)) := rfl

/-- Pointwise evaluation of `ecaGlobal`. -/
@[simp, grind =]
theorem ecaGlobal_apply (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) (c : BinConfig) (i : ℤ) :
    ecaGlobal δ c i = δ (c (i - 1)) (c i) (c (i + 1)) := by
  simp only [ecaGlobal_def, Dynamics.twoSidedCA_apply, Dynamics.twoSidedWindow_apply]
  have h0 : i - (1 : ℕ) + ((0 : Fin 3).1 : ℤ) = i - 1 := by omega
  have h1 : i - (1 : ℕ) + ((1 : Fin 3).1 : ℤ) = i := by omega
  have h2 : i - (1 : ℕ) + ((2 : Fin 3).1 : ℤ) = i + 1 := by omega
  rw [h0, h1, h2]

/-- The global transition function of a general Elementary Higher-Order Cellular Automaton (EHOCA)
of memory $m$ and radius $r$, shifting memory components downward and updating the top component
via a local rule $\delta : ((\mathbb{Z}/2\mathbb{Z})^{2r+1})^m \to \mathbb{Z}/2\mathbb{Z}$. -/
def ehocaGlobal (m r : ℕ)
    (δ : (Fin m → Fin (2 * r + 1) → ZMod 2) → ZMod 2)
    (e : Fin m → BinConfig) (k : Fin m) (i : ℤ) : ZMod 2 :=
  if h : k.1 + 1 < m then
    e ⟨k.1 + 1, h⟩ i
  else
    δ (fun j ↦ Dynamics.twoSidedWindow r (e j) i)

/-- Definitional expansion of `ehocaGlobal`. -/
theorem ehocaGlobal_def (m r : ℕ)
    (δ : (Fin m → Fin (2 * r + 1) → ZMod 2) → ZMod 2)
    (e : Fin m → BinConfig) (k : Fin m) (i : ℤ) :
    ehocaGlobal m r δ e k i =
      if h : k.1 + 1 < m then e ⟨k.1 + 1, h⟩ i
      else δ (fun j ↦ Dynamics.twoSidedWindow r (e j) i) := rfl

/-- Memory-shift evaluation of `ehocaGlobal` for lower components `k.1 + 1 < m`. -/
@[simp]
theorem ehocaGlobal_of_succ_lt {m r : ℕ}
    (δ : (Fin m → Fin (2 * r + 1) → ZMod 2) → ZMod 2)
    (e : Fin m → BinConfig) {k : Fin m} (hk : k.1 + 1 < m) (i : ℤ) :
    ehocaGlobal m r δ e k i = e ⟨k.1 + 1, hk⟩ i := by
  simp [ehocaGlobal_def, hk]

/-- Top-component evaluation of `ehocaGlobal` when `¬ (k.1 + 1 < m)`. -/
@[simp]
theorem ehocaGlobal_of_not_succ_lt {m r : ℕ}
    (δ : (Fin m → Fin (2 * r + 1) → ZMod 2) → ZMod 2)
    (e : Fin m → BinConfig) {k : Fin m} (hk : ¬ (k.1 + 1 < m)) (i : ℤ) :
    ehocaGlobal m r δ e k i = δ (fun j ↦ Dynamics.twoSidedWindow r (e j) i) := by
  simp [ehocaGlobal_def, hk]

/-! ### Reversible Elementary Second Order CA (RESOCA) -/

/-- The RESOCA global transition function $f_{\delta}(b, c) = (c,\; i \mapsto b_i + \delta(c_{i-1},
c_i, c_{i+1}))$ induced by a radius-$1$ ECA local rule $\delta$. -/
def resocaGlobal (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) (p : BinConfigPair) : BinConfigPair :=
  (p.2, fun i ↦ p.1 i + δ (p.2 (i - 1)) (p.2 i) (p.2 (i + 1)))

/-- Definitional expansion of `resocaGlobal`. -/
theorem resocaGlobal_def (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) (p : BinConfigPair) :
    resocaGlobal δ p = (p.2, fun i ↦ p.1 i + δ (p.2 (i - 1)) (p.2 i) (p.2 (i + 1))) := rfl

/-- First component of `resocaGlobal`. -/
@[simp, grind =]
theorem resocaGlobal_fst (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) (p : BinConfigPair) :
    (resocaGlobal δ p).1 = p.2 := rfl

/-- Second component of `resocaGlobal` evaluated at site `i`. -/
@[simp, grind =]
theorem resocaGlobal_snd_apply (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2)
    (p : BinConfigPair) (i : ℤ) :
    (resocaGlobal δ p).2 i = p.1 i + δ (p.2 (i - 1)) (p.2 i) (p.2 (i + 1)) := rfl

/-- `resocaGlobal δ` is the specialization of `ehocaGlobal 2 1` to the second-order local rule
`w ↦ w 0 1 + δ (w 1 0) (w 1 1) (w 1 2)`. -/
theorem resocaGlobal_eq_ehocaGlobal (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) (p : BinConfigPair) :
    let e : Fin 2 → BinConfig := fun k ↦ if k.1 = 0 then p.1 else p.2
    let δ' : (Fin 2 → Fin 3 → ZMod 2) → ZMod 2 :=
      fun w ↦ w 0 1 + δ (w 1 0) (w 1 1) (w 1 2)
    resocaGlobal δ p = (ehocaGlobal 2 1 δ' e 0, ehocaGlobal 2 1 δ' e 1) := by
  ext i
  · dsimp only
    rw [resocaGlobal_fst, ehocaGlobal_of_succ_lt _ _ (by omega)]
    rfl
  · dsimp only
    rw [resocaGlobal_snd_apply, ehocaGlobal_of_not_succ_lt _ _ (by omega)]
    simp only [Dynamics.twoSidedWindow_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    have h0 : i - (1 : ℕ) + (0 : ℕ) = i - 1 := by omega
    have h1 : i - (1 : ℕ) + (1 : ℕ) = i := by omega
    have h2 : i - (1 : ℕ) + ((2 : Fin 3).1 : ℤ) = i + 1 := by omega
    rw [h0, h1, h2]

/-- Explicit inverse of `resocaGlobal δ`: given $(c, d)$, recover $(i \mapsto d_i + \delta(c_{i-1},
c_i, c_{i+1}),\; c)$. -/
def resocaGlobalInv (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) (p : BinConfigPair) : BinConfigPair :=
  (fun i ↦ p.2 i + δ (p.1 (i - 1)) (p.1 i) (p.1 (i + 1)), p.1)

/-- Definitional expansion of `resocaGlobalInv`. -/
theorem resocaGlobalInv_def (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) (p : BinConfigPair) :
    resocaGlobalInv δ p = (fun i ↦ p.2 i + δ (p.1 (i - 1)) (p.1 i) (p.1 (i + 1)), p.1) := rfl

private lemma zmod2_add_add_cancel (a b : ZMod 2) : a + b + b = a := by
  decide +revert

/-- Every RESOCA global transition function is bijective (reversible), with explicit inverse
`resocaGlobalInv`. -/
def resocaGlobalEquiv (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) :
    BinConfigPair ≃ BinConfigPair where
  toFun := resocaGlobal δ
  invFun := resocaGlobalInv δ
  left_inv p := by
    ext i
    · exact zmod2_add_add_cancel (p.1 i) (δ (p.2 (i - 1)) (p.2 i) (p.2 (i + 1)))
    · rfl
  right_inv p := by
    ext i
    · rfl
    · exact zmod2_add_add_cancel (p.2 i) (δ (p.1 (i - 1)) (p.1 i) (p.1 (i + 1)))

/-- Forward application of `resocaGlobalEquiv`. -/
@[simp]
theorem resocaGlobalEquiv_apply (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) (p : BinConfigPair) :
    resocaGlobalEquiv δ p = resocaGlobal δ p := rfl

/-- Inverse application of `resocaGlobalEquiv`. -/
@[simp]
theorem resocaGlobalEquiv_symm_apply (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) (p : BinConfigPair) :
    (resocaGlobalEquiv δ).symm p = resocaGlobalInv δ p := rfl

/-- Every RESOCA global map is bijective. -/
theorem resocaGlobal_bijective (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) :
    Function.Bijective (resocaGlobal δ) :=
  (resocaGlobalEquiv δ).bijective

/-- Every RESOCA global map is injective. -/
theorem resocaGlobal_injective (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) :
    Function.Injective (resocaGlobal δ) :=
  (resocaGlobalEquiv δ).injective

/-- Product equivalence identifying `BinConfigPair` with configurations over the product alphabet
`ZMod 2 × ZMod 2`. -/
def pairToProdEquiv : BinConfigPair ≃ (ℤ → ZMod 2 × ZMod 2) where
  toFun p i := (p.1 i, p.2 i)
  invFun x := (fun i ↦ (x i).1, fun i ↦ (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward application of `pairToProdEquiv`. -/
@[simp]
theorem pairToProdEquiv_apply (p : BinConfigPair) (i : ℤ) :
    pairToProdEquiv p i = (p.1 i, p.2 i) := rfl

/-- Inverse application of `pairToProdEquiv`. -/
@[simp]
theorem pairToProdEquiv_symm_apply (x : ℤ → ZMod 2 × ZMod 2) :
    pairToProdEquiv.symm x = (fun i ↦ (x i).1, fun i ↦ (x i).2) := rfl

/-- Every RESOCA is conjugated via `pairToProdEquiv` to a standard radius-$1$ two-sided CA over
the four-letter alphabet `ZMod 2 × ZMod 2`. -/
theorem pairToProdEquiv_resocaGlobal (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2) (p : BinConfigPair) :
    pairToProdEquiv (resocaGlobal δ p) =
      Dynamics.twoSidedCA 1
        (fun w : Fin 3 → ZMod 2 × ZMod 2 ↦
          ((w 1).2, (w 1).1 + δ (w 0).2 (w 1).2 (w 2).2))
        (pairToProdEquiv p) := by
  funext i
  simp only [pairToProdEquiv_apply, resocaGlobal_fst, resocaGlobal_snd_apply,
    Dynamics.twoSidedCA_apply, Dynamics.twoSidedWindow_apply]
  have h0 : i - (1 : ℕ) + ((0 : Fin 3).1 : ℤ) = i - 1 := by omega
  have h1 : i - (1 : ℕ) + ((1 : Fin 3).1 : ℤ) = i := by omega
  have h2 : i - (1 : ℕ) + ((2 : Fin 3).1 : ℤ) = i + 1 := by omega
  rw [h0, h1, h2]

/-- The inverse `resocaGlobalInv δ` is also conjugated via `pairToProdEquiv` to a radius-$1$
two-sided CA over `ZMod 2 × ZMod 2`, witnessing CA reversibility directly. -/
theorem pairToProdEquiv_resocaGlobalInv (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2)
    (p : BinConfigPair) :
    pairToProdEquiv (resocaGlobalInv δ p) =
      Dynamics.twoSidedCA 1
        (fun w : Fin 3 → ZMod 2 × ZMod 2 ↦
          ((w 1).2 + δ (w 0).1 (w 1).1 (w 2).1, (w 1).1))
        (pairToProdEquiv p) := by
  funext i
  simp only [pairToProdEquiv_apply, resocaGlobalInv_def,
    Dynamics.twoSidedCA_apply, Dynamics.twoSidedWindow_apply]
  have h0 : i - (1 : ℕ) + ((0 : Fin 3).1 : ℤ) = i - 1 := by omega
  have h1 : i - (1 : ℕ) + ((1 : Fin 3).1 : ℤ) = i := by omega
  have h2 : i - (1 : ℕ) + ((2 : Fin 3).1 : ℤ) = i + 1 := by omega
  rw [h0, h1, h2]

/-- Every RESOCA commutes with spatial shifts `shiftPair k`. -/
theorem resocaGlobal_shiftPair (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2)
    (k : ℤ) (p : BinConfigPair) :
    resocaGlobal δ (shiftPair k p) = shiftPair k (resocaGlobal δ p) := by
  ext i
  · rfl
  · simp only [resocaGlobal_snd_apply, shiftPair_fst, shiftPair_snd, shiftConfig_apply]
    congr 2 <;> [exact congrArg p.2 (by omega); exact congrArg p.2 (by omega)]

/-- Iterates of every RESOCA commute with spatial shifts `shiftPair k`. -/
theorem resocaGlobal_iterate_shiftPair (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2)
    (t : ℕ) (k : ℤ) (p : BinConfigPair) :
    (resocaGlobal δ)^[t] (shiftPair k p) = shiftPair k ((resocaGlobal δ)^[t] p) :=
  Function.Commute.iterate_left (resocaGlobal_shiftPair δ k) t p

/-- Spatial shifting preserves periodic-point membership with the same period. -/
theorem isPeriodicPt_resocaGlobal_shiftPair_iff (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2)
    (k : ℤ) (n : ℕ) (p : BinConfigPair) :
    Function.IsPeriodicPt (resocaGlobal δ) n (shiftPair k p) ↔
      Function.IsPeriodicPt (resocaGlobal δ) n p := by
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, resocaGlobal_iterate_shiftPair]
  exact (shiftPairEquiv k).injective.eq_iff

/-- Spatial shifting preserves minimal period of any RESOCA. -/
theorem minimalPeriod_resocaGlobal_shiftPair (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2)
    (k : ℤ) (p : BinConfigPair) :
    Function.minimalPeriod (resocaGlobal δ) (shiftPair k p) =
      Function.minimalPeriod (resocaGlobal δ) p := by
  apply Nat.dvd_antisymm
  · have h := Function.isPeriodicPt_minimalPeriod (resocaGlobal δ) p
    rw [← isPeriodicPt_resocaGlobal_shiftPair_iff δ k] at h
    exact h.minimalPeriod_dvd
  · have h := Function.isPeriodicPt_minimalPeriod (resocaGlobal δ) (shiftPair k p)
    rw [isPeriodicPt_resocaGlobal_shiftPair_iff δ k] at h
    exact h.minimalPeriod_dvd

/-- For $t \ge 1$, the first component of $f_\delta^t(p)$ equals the second component of
$f_\delta^{t-1}(p)$. -/
theorem resocaGlobal_iterate_succ_fst (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2)
    (t : ℕ) (p : BinConfigPair) :
    ((resocaGlobal δ)^[t + 1] p).1 = ((resocaGlobal δ)^[t] p).2 := by
  rw [Function.iterate_succ_apply']
  rfl

/-- Second-order recurrence for the second component $d^t = (f_\delta^t(p))_2$ at $t + 2$:
$d^{t+2}_i = d^t_i + \delta(d^{t+1}_{i-1}, d^{t+1}_i, d^{t+1}_{i+1})$. -/
theorem resocaGlobal_iterate_add_two_snd (δ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2)
    (t : ℕ) (p : BinConfigPair) (i : ℤ) :
    ((resocaGlobal δ)^[t + 2] p).2 i =
      ((resocaGlobal δ)^[t] p).2 i +
        δ (((resocaGlobal δ)^[t + 1] p).2 (i - 1))
          (((resocaGlobal δ)^[t + 1] p).2 i)
          (((resocaGlobal δ)^[t + 1] p).2 (i + 1)) := by
  rw [Function.iterate_succ_apply' (resocaGlobal δ) (t + 1), resocaGlobal_snd_apply,
    resocaGlobal_iterate_succ_fst]

/-! ### Elementary Rule 115 and RESOCA 115 -/

/-- The local rule $\delta_{115} : (\mathbb{Z}/2\mathbb{Z})^3 \to \mathbb{Z}/2\mathbb{Z}$ of
elementary cellular automaton rule 115:
$111 \mapsto 0$, $110 \mapsto 1$, $101 \mapsto 1$, $100 \mapsto 1$,
$011 \mapsto 0$, $010 \mapsto 0$, $001 \mapsto 1$, $000 \mapsto 1$. -/
def rule115 (d e f : ZMod 2) : ZMod 2 :=
  ecaLocalRule 115 d e f

/-- Definitional expansion of `rule115`. -/
theorem rule115_def (d e f : ZMod 2) : rule115 d e f = ecaLocalRule 115 d e f := rfl

/-- Explicit verification of all 8 lookup-table entries for elementary rule 115. -/
theorem rule115_table :
    rule115 1 1 1 = 0 ∧ rule115 1 1 0 = 1 ∧ rule115 1 0 1 = 1 ∧ rule115 1 0 0 = 1 ∧
    rule115 0 1 1 = 0 ∧ rule115 0 1 0 = 0 ∧ rule115 0 0 1 = 1 ∧ rule115 0 0 0 = 1 := by
  decide

/-- Algebraic characterization of `rule115`: $\delta_{115}(d, 0, f) = 1$ for all $d, f$. -/
@[simp]
theorem rule115_zero_mid (d f : ZMod 2) : rule115 d 0 f = 1 := by
  decide +revert

/-- $\delta_{115}(0, 0, x) = 1$ for all $x \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem rule115_00x (x : ZMod 2) : rule115 0 0 x = 1 := rule115_zero_mid 0 x

/-- $\delta_{115}(x, 0, 0) = 1$ for all $x \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem rule115_x00 (x : ZMod 2) : rule115 x 0 0 = 1 := rule115_zero_mid x 0

/-- $\delta_{115}(x, 1, 1) = 0$ for all $x \in \mathbb{Z}/2\mathbb{Z}$. -/
@[simp]
theorem rule115_x11 (x : ZMod 2) : rule115 x 1 1 = 0 := by
  decide +revert

/-- $\delta_{115}(1, 0, x) = 1$ for all $x \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem rule115_10x (x : ZMod 2) : rule115 1 0 x = 1 := rule115_zero_mid 1 x

/-- $\delta_{115}(0, 1, x) = 0$ for all $x \in \mathbb{Z}/2\mathbb{Z}$. -/
@[simp]
theorem rule115_01x (x : ZMod 2) : rule115 0 1 x = 0 := by
  decide +revert

/-- $1 + \delta_{115}(0, x, y) = x$ for all $x, y \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem one_add_rule115_0xy (x y : ZMod 2) : 1 + rule115 0 x y = x := by
  decide +revert

/-- $x + \delta_{115}(0, x, y) = 1$ for all $x, y \in \mathbb{Z}/2\mathbb{Z}$. -/
theorem add_rule115_0xy (x y : ZMod 2) : x + rule115 0 x y = 1 := by
  decide +revert

/-- $x + \delta_{115}(1, 1, y) = 1 - (x + y)$ in $\mathbb{Z}/2\mathbb{Z}$. -/
theorem add_rule115_11y (x y : ZMod 2) : x + rule115 1 1 y = 1 - (x + y) := by
  decide +revert

/-- The global transition function $f$ of RESOCA 115. -/
def resoca115 : BinConfigPair → BinConfigPair :=
  resocaGlobal rule115

/-- Definitional expansion of `resoca115`. -/
theorem resoca115_def : resoca115 = resocaGlobal rule115 := rfl

/-- First component of `resoca115`. -/
@[simp, grind =]
theorem resoca115_fst (p : BinConfigPair) : (resoca115 p).1 = p.2 := rfl

/-- Second component of `resoca115` evaluated at site `i`. -/
@[simp, grind =]
theorem resoca115_snd_apply (p : BinConfigPair) (i : ℤ) :
    (resoca115 p).2 i = p.1 i + rule115 (p.2 (i - 1)) (p.2 i) (p.2 (i + 1)) := rfl

/-- `resoca115` as an explicit bijection on `BinConfigPair`. -/
def resoca115Equiv : BinConfigPair ≃ BinConfigPair :=
  resocaGlobalEquiv rule115

/-- Forward application of `resoca115Equiv`. -/
@[simp]
theorem resoca115Equiv_apply (p : BinConfigPair) : resoca115Equiv p = resoca115 p := rfl

/-- Inverse application of `resoca115Equiv`. -/
@[simp]
theorem resoca115Equiv_symm_apply (p : BinConfigPair) :
    resoca115Equiv.symm p = resocaGlobalInv rule115 p := rfl

/-- `resoca115` is bijective (reversible). -/
theorem resoca115_bijective : Function.Bijective resoca115 :=
  resocaGlobal_bijective rule115

/-- `resoca115` is injective. -/
theorem resoca115_injective : Function.Injective resoca115 :=
  resocaGlobal_injective rule115

/-- `resoca115` commutes with spatial shifts. -/
theorem resoca115_shiftPair (k : ℤ) (p : BinConfigPair) :
    resoca115 (shiftPair k p) = shiftPair k (resoca115 p) :=
  resocaGlobal_shiftPair rule115 k p

/-- Iterates of `resoca115` commute with spatial shifts. -/
theorem resoca115_iterate_shiftPair (t : ℕ) (k : ℤ) (p : BinConfigPair) :
    resoca115^[t] (shiftPair k p) = shiftPair k (resoca115^[t] p) :=
  resocaGlobal_iterate_shiftPair rule115 t k p

/-- Spatial shifting preserves periodic-point membership under `resoca115`. -/
theorem isPeriodicPt_resoca115_shiftPair_iff (k : ℤ) (n : ℕ) (p : BinConfigPair) :
    Function.IsPeriodicPt resoca115 n (shiftPair k p) ↔
      Function.IsPeriodicPt resoca115 n p :=
  isPeriodicPt_resocaGlobal_shiftPair_iff rule115 k n p

/-- Spatial shifting preserves minimal period under `resoca115`. -/
theorem minimalPeriod_resoca115_shiftPair (k : ℤ) (p : BinConfigPair) :
    Function.minimalPeriod resoca115 (shiftPair k p) = Function.minimalPeriod resoca115 p :=
  minimalPeriod_resocaGlobal_shiftPair rule115 k p

/-- First component of `resoca115^[t + 1] p` equals the second component of `resoca115^[t] p`. -/
theorem resoca115_iterate_succ_fst (t : ℕ) (p : BinConfigPair) :
    (resoca115^[t + 1] p).1 = (resoca115^[t] p).2 :=
  resocaGlobal_iterate_succ_fst rule115 t p

/-- Second-order recurrence for `(resoca115^[t + 2] p).2 i`. -/
theorem resoca115_iterate_add_two_snd (t : ℕ) (p : BinConfigPair) (i : ℤ) :
    (resoca115^[t + 2] p).2 i =
      (resoca115^[t] p).2 i +
        rule115 ((resoca115^[t + 1] p).2 (i - 1))
          ((resoca115^[t + 1] p).2 i)
          ((resoca115^[t + 1] p).2 (i + 1)) :=
  resocaGlobal_iterate_add_two_snd rule115 t p i

/-! ### Background sequence and finite configurations -/

/-- The background bit at time $t \in \mathbb{N}$: $1$ when $t \equiv 1 \pmod 3$ and $0$
otherwise, forming the period-3 column $[0, 1, 0, 0, 1, 0, \dots]$ of the second component of
$f^t(\underline{0}, \underline{0})$. -/
def bgBit (t : ℕ) : ZMod 2 :=
  if t % 3 = 1 then 1 else 0

/-- Definitional expansion of `bgBit`. -/
theorem bgBit_def (t : ℕ) : bgBit t = if t % 3 = 1 then 1 else 0 := rfl

/-- `bgBit` at multiples of $3$ is $0$. -/
@[simp]
theorem bgBit_of_mod_three_eq_zero {t : ℕ} (h : t % 3 = 0) : bgBit t = 0 := by
  simp [bgBit_def, h]

/-- `bgBit` at $t \equiv 1 \pmod 3$ is $1$. -/
@[simp]
theorem bgBit_of_mod_three_eq_one {t : ℕ} (h : t % 3 = 1) : bgBit t = 1 := by
  simp [bgBit_def, h]

/-- `bgBit` at $t \equiv 2 \pmod 3$ is $0$. -/
@[simp]
theorem bgBit_of_mod_three_eq_two {t : ℕ} (h : t % 3 = 2) : bgBit t = 0 := by
  simp [bgBit_def, h]

/-- `bgBit` is periodic with period $3$. -/
@[simp]
theorem bgBit_add_three (t : ℕ) : bgBit (t + 3) = bgBit t := by
  simp [bgBit_def]

/-- The background bit of the first component at time $t \in \mathbb{N}$: $1$ when
$t \equiv 2 \pmod 3$ and $0$ otherwise. -/
def bgFstBit (t : ℕ) : ZMod 2 :=
  if t % 3 = 2 then 1 else 0

/-- Definitional expansion of `bgFstBit`. -/
theorem bgFstBit_def (t : ℕ) : bgFstBit t = if t % 3 = 2 then 1 else 0 := rfl

/-- `bgFstBit (t + 1) = bgBit t` for all $t \in \mathbb{N}$. -/
@[simp]
theorem bgFstBit_succ (t : ℕ) : bgFstBit (t + 1) = bgBit t := by
  simp only [bgFstBit_def, bgBit_def]
  have : (t + 1) % 3 = 2 ↔ t % 3 = 1 := by omega
  simp [this]

/-- The background configuration pair at time $t \in \mathbb{N}$. -/
def bgPair (t : ℕ) : BinConfigPair :=
  (fun _ ↦ bgFstBit t, fun _ ↦ bgBit t)

/-- Definitional expansion of `bgPair`. -/
theorem bgPair_def (t : ℕ) : bgPair t = (fun _ ↦ bgFstBit t, fun _ ↦ bgBit t) := rfl

/-- One step of `resoca115` advances `bgPair t` to `bgPair (t + 1)`. -/
theorem resoca115_bgPair (t : ℕ) : resoca115 (bgPair t) = bgPair (t + 1) := by
  ext i
  · simp only [resoca115_fst, bgPair_def, bgFstBit_succ]
  · simp only [resoca115_snd_apply, bgPair_def, bgFstBit_def, bgBit_def]
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with h | h | h
    · have h1 : (t + 1) % 3 = 1 := by omega
      simp [h, h1]
    · have h1 : (t + 1) % 3 = 2 := by omega
      simp [h, h1]
    · have h1 : (t + 1) % 3 = 0 := by omega
      have hb : (if t % 3 = 2 then (1 : ZMod 2) else 0) = 1 := by simp [h]
      have hc : (if t % 3 = 1 then (1 : ZMod 2) else 0) = 0 := by
        have : t % 3 ≠ 1 := by omega
        simp [this]
      have hd : (if (t + 1) % 3 = 1 then (1 : ZMod 2) else 0) = 0 := by
        have : (t + 1) % 3 ≠ 1 := by omega
        simp [this]
      rw [hb, hc, hd, rule115_zero_mid]
      decide

/-- The $t$-th iterate of `resoca115` on $(\underline{0}, \underline{0})$ is `bgPair t`. -/
theorem resoca115_iterate_zero (t : ℕ) :
    resoca115^[t] (zeroConfig, zeroConfig) = bgPair t := by
  induction t with
  | zero =>
    ext i <;> simp [bgPair_def, bgFstBit_def]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, resoca115_bgPair]

/-- The all-zero pair $(\underline{0}, \underline{0})$ has minimal period $3$ under `resoca115`. -/
theorem minimalPeriod_resoca115_zero :
    Function.minimalPeriod resoca115 (zeroConfig, zeroConfig) = 3 := by
  have hper3 : Function.IsPeriodicPt resoca115 3 (zeroConfig, zeroConfig) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, resoca115_iterate_zero]
    ext i <;> simp [bgPair_def]
  have hne1 : resoca115^[1] (zeroConfig, zeroConfig) ≠ (zeroConfig, zeroConfig) := by
    intro h
    have h0 := congrArg (fun p : BinConfigPair ↦ p.2 0) h
    rw [resoca115_iterate_zero] at h0
    simp [bgPair_def] at h0
  have hne2 : resoca115^[2] (zeroConfig, zeroConfig) ≠ (zeroConfig, zeroConfig) := by
    intro h
    have h0 := congrArg (fun p : BinConfigPair ↦ p.1 0) h
    rw [resoca115_iterate_zero] at h0
    simp [bgPair_def] at h0
  have hdvd : Function.minimalPeriod resoca115 (zeroConfig, zeroConfig) ∣ 3 :=
    hper3.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod resoca115 (zeroConfig, zeroConfig) :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by omega, hper3⟩
  have hle : Function.minimalPeriod resoca115 (zeroConfig, zeroConfig) ≤ 3 :=
    Nat.le_of_dvd (by omega) hdvd
  interval_cases h : Function.minimalPeriod resoca115 (zeroConfig, zeroConfig)
  · exfalso; exact hne1 (h ▸ Function.isPeriodicPt_minimalPeriod resoca115 (zeroConfig, zeroConfig))
  · exfalso; exact hne2 (h ▸ Function.isPeriodicPt_minimalPeriod resoca115 (zeroConfig, zeroConfig))
  · rfl

/-- The support `{i : ℤ | c i = 1}` of a binary configuration. -/
def configSupport (c : BinConfig) : Set ℤ := {i : ℤ | c i = 1}

/-- Definitional expansion of `configSupport`. -/
theorem configSupport_def (c : BinConfig) : configSupport c = {i : ℤ | c i = 1} := rfl

/-- Membership in `configSupport`. -/
@[simp, grind =]
theorem mem_configSupport {c : BinConfig} {i : ℤ} : i ∈ configSupport c ↔ c i = 1 := Iff.rfl

/-- A binary configuration is finite iff only finitely many cells have state $1$. -/
def IsFiniteConfig (c : BinConfig) : Prop := (configSupport c).Finite

/-- Definitional expansion of `IsFiniteConfig`. -/
theorem isFiniteConfig_def (c : BinConfig) : IsFiniteConfig c ↔ (configSupport c).Finite := Iff.rfl

/-- A configuration pair $(b, c)$ is finite iff both $b$ and $c$ are finite. -/
def IsFinitePair (p : BinConfigPair) : Prop := IsFiniteConfig p.1 ∧ IsFiniteConfig p.2

/-- Definitional expansion of `IsFinitePair`. -/
theorem isFinitePair_def (p : BinConfigPair) :
    IsFinitePair p ↔ IsFiniteConfig p.1 ∧ IsFiniteConfig p.2 := Iff.rfl

/-- The combined support `{i : ℤ | p.1 i = 1 ∨ p.2 i = 1}` of a configuration pair. -/
def pairSupport (p : BinConfigPair) : Set ℤ := configSupport p.1 ∪ configSupport p.2

/-- Definitional expansion of `pairSupport`. -/
theorem pairSupport_def (p : BinConfigPair) :
    pairSupport p = configSupport p.1 ∪ configSupport p.2 := rfl

/-- Membership in `pairSupport`. -/
@[simp, grind =]
theorem mem_pairSupport {p : BinConfigPair} {i : ℤ} :
    i ∈ pairSupport p ↔ p.1 i = 1 ∨ p.2 i = 1 := Iff.rfl

/-- `IsFinitePair p` holds iff `pairSupport p` is finite. -/
theorem isFinitePair_iff_pairSupport_finite (p : BinConfigPair) :
    IsFinitePair p ↔ (pairSupport p).Finite := by
  rw [isFinitePair_def, pairSupport_def, Set.finite_union]
  rfl

/-- `zeroConfig` is finite. -/
theorem isFiniteConfig_zero : IsFiniteConfig zeroConfig := by
  have : configSupport zeroConfig = ∅ := by ext i; simp
  rw [isFiniteConfig_def, this]
  exact Set.finite_empty

/-- `unitConfig` is finite. -/
theorem isFiniteConfig_unit : IsFiniteConfig unitConfig := by
  have : configSupport unitConfig = {0} := by
    ext i; simp only [mem_configSupport, unitConfig_apply, Set.mem_singleton_iff]
    split_ifs with h <;> simp [h]
  rw [isFiniteConfig_def, this]
  exact Set.finite_singleton 0

/-- Spatial shift preserves finiteness of a configuration. -/
theorem isFiniteConfig_shiftConfig (k : ℤ) {c : BinConfig} (hc : IsFiniteConfig c) :
    IsFiniteConfig (shiftConfig k c) := by
  have hsub : configSupport (shiftConfig k c) = (fun i ↦ i + k) ⁻¹' configSupport c := rfl
  rw [isFiniteConfig_def, hsub]
  exact hc.preimage (add_left_injective k).injOn

/-- Spatial shift preserves finiteness of a configuration pair. -/
theorem isFinitePair_shiftPair (k : ℤ) {p : BinConfigPair} (hp : IsFinitePair p) :
    IsFinitePair (shiftPair k p) :=
  ⟨isFiniteConfig_shiftConfig k hp.1, isFiniteConfig_shiftConfig k hp.2⟩

private lemma zmod2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  revert x h; decide

/-- `pairSupport p` is empty iff `p = (zeroConfig, zeroConfig)`. -/
theorem pairSupport_eq_empty_iff (p : BinConfigPair) :
    pairSupport p = ∅ ↔ p = (zeroConfig, zeroConfig) := by
  constructor
  · intro h
    ext i
    · refine zmod2_eq_zero_of_ne_one fun h1 ↦ ?_
      have : i ∈ pairSupport p := Or.inl h1
      rw [h] at this; exact this
    · refine zmod2_eq_zero_of_ne_one fun h1 ↦ ?_
      have : i ∈ pairSupport p := Or.inr h1
      rw [h] at this; exact this
  · rintro rfl
    ext i; simp

/-- `pairSupport p` is nonempty iff `p ≠ (zeroConfig, zeroConfig)`. -/
theorem pairSupport_nonempty_iff (p : BinConfigPair) :
    (pairSupport p).Nonempty ↔ p ≠ (zeroConfig, zeroConfig) := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, pairSupport_eq_empty_iff]

/-- The set of sites where a configuration pair $q$ differs from the background pair at time $t$:
`nonBgSupport t q = {i : ℤ | q.1 i ≠ bgFstBit t ∨ q.2 i ≠ bgBit t}`.
For $t \equiv 0 \pmod 3$, this coincides identically with `pairSupport q`. -/
def nonBgSupport (t : ℕ) (q : BinConfigPair) : Set ℤ :=
  {i : ℤ | q.1 i ≠ bgFstBit t ∨ q.2 i ≠ bgBit t}

/-- Definitional expansion of `nonBgSupport`. -/
theorem nonBgSupport_def (t : ℕ) (q : BinConfigPair) :
    nonBgSupport t q = {i : ℤ | q.1 i ≠ bgFstBit t ∨ q.2 i ≠ bgBit t} := rfl

/-- Membership in `nonBgSupport`. -/
@[simp, grind =]
theorem mem_nonBgSupport {t : ℕ} {q : BinConfigPair} {i : ℤ} :
    i ∈ nonBgSupport t q ↔ q.1 i ≠ bgFstBit t ∨ q.2 i ≠ bgBit t := Iff.rfl

/-- At $t \equiv 0 \pmod 3$, `nonBgSupport t q` equals `pairSupport q`. -/
theorem nonBgSupport_eq_pairSupport {t : ℕ} (ht : t % 3 = 0) (q : BinConfigPair) :
    nonBgSupport t q = pairSupport q := by
  ext i
  simp only [mem_nonBgSupport, mem_pairSupport, bgFstBit_def, bgBit_def, ht]
  have hne : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 := by decide
  simp [hne]

/-- Minimum index of a finite nonempty configuration's support (`min c`). -/
noncomputable def configMin (c : BinConfig) (hfin : IsFiniteConfig c)
    (hne : (configSupport c).Nonempty) : ℤ :=
  hfin.toFinset.min' (Set.Finite.toFinset_nonempty hfin |>.mpr hne)

/-- Definitional expansion of `configMin`. -/
theorem configMin_def (c : BinConfig) (hfin : IsFiniteConfig c)
    (hne : (configSupport c).Nonempty) :
    configMin c hfin hne =
      hfin.toFinset.min' ((Set.Finite.toFinset_nonempty hfin).mpr hne) := rfl

/-- `configMin` belongs to `configSupport`. -/
theorem configMin_mem (c : BinConfig) (hfin : IsFiniteConfig c)
    (hne : (configSupport c).Nonempty) :
    configMin c hfin hne ∈ configSupport c :=
  (Set.Finite.mem_toFinset hfin).mp
    (Finset.min'_mem hfin.toFinset ((Set.Finite.toFinset_nonempty hfin).mpr hne))

/-- Every element of `configSupport` is at least `configMin`. -/
theorem configMin_le {c : BinConfig} (hfin : IsFiniteConfig c)
    (hne : (configSupport c).Nonempty) {i : ℤ} (hi : i ∈ configSupport c) :
    configMin c hfin hne ≤ i :=
  Finset.min'_le hfin.toFinset i ((Set.Finite.mem_toFinset hfin).mpr hi)

/-- Maximum index of a finite nonempty configuration's support (`max c`). -/
noncomputable def configMax (c : BinConfig) (hfin : IsFiniteConfig c)
    (hne : (configSupport c).Nonempty) : ℤ :=
  hfin.toFinset.max' (Set.Finite.toFinset_nonempty hfin |>.mpr hne)

/-- Definitional expansion of `configMax`. -/
theorem configMax_def (c : BinConfig) (hfin : IsFiniteConfig c)
    (hne : (configSupport c).Nonempty) :
    configMax c hfin hne =
      hfin.toFinset.max' ((Set.Finite.toFinset_nonempty hfin).mpr hne) := rfl

/-- `configMax` belongs to `configSupport`. -/
theorem configMax_mem (c : BinConfig) (hfin : IsFiniteConfig c)
    (hne : (configSupport c).Nonempty) :
    configMax c hfin hne ∈ configSupport c :=
  (Set.Finite.mem_toFinset hfin).mp
    (Finset.max'_mem hfin.toFinset ((Set.Finite.toFinset_nonempty hfin).mpr hne))

/-- Every element of `configSupport` is at most `configMax`. -/
theorem le_configMax {c : BinConfig} (hfin : IsFiniteConfig c)
    (hne : (configSupport c).Nonempty) {i : ℤ} (hi : i ∈ configSupport c) :
    i ≤ configMax c hfin hne :=
  Finset.le_max' hfin.toFinset i ((Set.Finite.mem_toFinset hfin).mpr hi)

/-- `configMin ≤ configMax`. -/
theorem configMin_le_configMax (c : BinConfig) (hfin : IsFiniteConfig c)
    (hne : (configSupport c).Nonempty) :
    configMin c hfin hne ≤ configMax c hfin hne :=
  configMin_le hfin hne (configMax_mem c hfin hne)

/-- Length $|c| = |\max c - \min c| + 1$ of a finite nonempty configuration. -/
noncomputable def configLen (c : BinConfig) (hfin : IsFiniteConfig c)
    (hne : (configSupport c).Nonempty) : ℕ :=
  (configMax c hfin hne - configMin c hfin hne).natAbs + 1

/-- Definitional expansion of `configLen`. -/
theorem configLen_def (c : BinConfig) (hfin : IsFiniteConfig c)
    (hne : (configSupport c).Nonempty) :
    configLen c hfin hne = (configMax c hfin hne - configMin c hfin hne).natAbs + 1 := rfl

/-- Minimum index $\min \vec{c}$ of the combined support of a nonzero finite pair. -/
noncomputable def pairMin (p : BinConfigPair) (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) : ℤ :=
  ((isFinitePair_iff_pairSupport_finite p).mp hfin).toFinset.min'
    ((Set.Finite.toFinset_nonempty _).mpr ((pairSupport_nonempty_iff p).mpr hne))

/-- Definitional expansion of `pairMin`. -/
theorem pairMin_def (p : BinConfigPair) (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) :
    pairMin p hfin hne =
      ((isFinitePair_iff_pairSupport_finite p).mp hfin).toFinset.min'
        ((Set.Finite.toFinset_nonempty _).mpr ((pairSupport_nonempty_iff p).mpr hne)) := rfl

/-- Maximum index $\max \vec{c}$ of the combined support of a nonzero finite pair. -/
noncomputable def pairMax (p : BinConfigPair) (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) : ℤ :=
  ((isFinitePair_iff_pairSupport_finite p).mp hfin).toFinset.max'
    ((Set.Finite.toFinset_nonempty _).mpr ((pairSupport_nonempty_iff p).mpr hne))

/-- Definitional expansion of `pairMax`. -/
theorem pairMax_def (p : BinConfigPair) (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) :
    pairMax p hfin hne =
      ((isFinitePair_iff_pairSupport_finite p).mp hfin).toFinset.max'
        ((Set.Finite.toFinset_nonempty _).mpr ((pairSupport_nonempty_iff p).mpr hne)) := rfl

/-- Length $|\vec{c}| = |\max \vec{c} - \min \vec{c}| + 1$ of a nonzero finite pair. -/
noncomputable def pairLen (p : BinConfigPair) (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) : ℕ :=
  (pairMax p hfin hne - pairMin p hfin hne).natAbs + 1

/-- Definitional expansion of `pairLen`. -/
theorem pairLen_def (p : BinConfigPair) (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) :
    pairLen p hfin hne = (pairMax p hfin hne - pairMin p hfin hne).natAbs + 1 := rfl

/-- `pairMin` belongs to `pairSupport`. -/
theorem pairMin_mem (p : BinConfigPair) (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) :
    pairMin p hfin hne ∈ pairSupport p := by
  have h := Finset.min'_mem (((isFinitePair_iff_pairSupport_finite p).mp hfin).toFinset)
    ((Set.Finite.toFinset_nonempty _).mpr ((pairSupport_nonempty_iff p).mpr hne))
  exact (Set.Finite.mem_toFinset _).mp h

/-- `pairMax` belongs to `pairSupport`. -/
theorem pairMax_mem (p : BinConfigPair) (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) :
    pairMax p hfin hne ∈ pairSupport p := by
  have h := Finset.max'_mem (((isFinitePair_iff_pairSupport_finite p).mp hfin).toFinset)
    ((Set.Finite.toFinset_nonempty _).mpr ((pairSupport_nonempty_iff p).mpr hne))
  exact (Set.Finite.mem_toFinset _).mp h

/-- Every site strictly below `pairMin` is `(0, 0)`. -/
theorem eq_zero_of_lt_pairMin {p : BinConfigPair} (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) {i : ℤ} (hi : i < pairMin p hfin hne) :
    p.1 i = 0 ∧ p.2 i = 0 := by
  have hnot : i ∉ pairSupport p := by
    intro hmem
    have hle : pairMin p hfin hne ≤ i :=
      Finset.min'_le _ i ((Set.Finite.mem_toFinset _).mpr hmem)
    omega
  simp only [mem_pairSupport, not_or] at hnot
  exact ⟨zmod2_eq_zero_of_ne_one hnot.1, zmod2_eq_zero_of_ne_one hnot.2⟩

/-- Every site strictly above `pairMax` is `(0, 0)`. -/
theorem eq_zero_of_pairMax_lt {p : BinConfigPair} (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) {i : ℤ} (hi : pairMax p hfin hne < i) :
    p.1 i = 0 ∧ p.2 i = 0 := by
  have hnot : i ∉ pairSupport p := by
    intro hmem
    have hle : i ≤ pairMax p hfin hne :=
      Finset.le_max' _ i ((Set.Finite.mem_toFinset _).mpr hmem)
    omega
  simp only [mem_pairSupport, not_or] at hnot
  exact ⟨zmod2_eq_zero_of_ne_one hnot.1, zmod2_eq_zero_of_ne_one hnot.2⟩

/-- `pairMin ≤ pairMax`. -/
theorem pairMin_le_pairMax (p : BinConfigPair) (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) :
    pairMin p hfin hne ≤ pairMax p hfin hne :=
  Finset.min'_le _ _ ((Set.Finite.mem_toFinset _).mpr (pairMax_mem p hfin hne))

/-- Every element of `pairSupport` is at least `pairMin`. -/
theorem pairMin_le {p : BinConfigPair} (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) {i : ℤ} (hi : i ∈ pairSupport p) :
    pairMin p hfin hne ≤ i :=
  Finset.min'_le _ i ((Set.Finite.mem_toFinset _).mpr hi)

/-- Every element of `pairSupport` is at most `pairMax`. -/
theorem le_pairMax {p : BinConfigPair} (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) {i : ℤ} (hi : i ∈ pairSupport p) :
    i ≤ pairMax p hfin hne :=
  Finset.le_max' _ i ((Set.Finite.mem_toFinset _).mpr hi)

/-- When both components of a finite pair `p = (b, c)` have nonempty support, `pairMin p` equals
`min (configMin b) (configMin c)`. -/
theorem pairMin_eq_min_configMin {p : BinConfigPair} (hfin : IsFinitePair p)
    (hb : (configSupport p.1).Nonempty) (hc : (configSupport p.2).Nonempty)
    (hne : p ≠ (zeroConfig, zeroConfig)) :
    pairMin p hfin hne = min (configMin p.1 hfin.1 hb) (configMin p.2 hfin.2 hc) := by
  apply le_antisymm
  · exact le_min
      (pairMin_le hfin hne (Or.inl (configMin_mem p.1 hfin.1 hb)))
      (pairMin_le hfin hne (Or.inr (configMin_mem p.2 hfin.2 hc)))
  · rcases pairMin_mem p hfin hne with h1 | h2
    · exact le_trans (min_le_left _ _) (configMin_le hfin.1 hb h1)
    · exact le_trans (min_le_right _ _) (configMin_le hfin.2 hc h2)

/-- When both components of a finite pair `p = (b, c)` have nonempty support, `pairMax p` equals
`max (configMax b) (configMax c)`. -/
theorem pairMax_eq_max_configMax {p : BinConfigPair} (hfin : IsFinitePair p)
    (hb : (configSupport p.1).Nonempty) (hc : (configSupport p.2).Nonempty)
    (hne : p ≠ (zeroConfig, zeroConfig)) :
    pairMax p hfin hne = max (configMax p.1 hfin.1 hb) (configMax p.2 hfin.2 hc) := by
  apply le_antisymm
  · rcases pairMax_mem p hfin hne with h1 | h2
    · exact le_trans (le_configMax hfin.1 hb h1) (le_max_left _ _)
    · exact le_trans (le_configMax hfin.2 hc h2) (le_max_right _ _)
  · exact max_le
      (le_pairMax hfin hne (Or.inl (configMax_mem p.1 hfin.1 hb)))
      (le_pairMax hfin hne (Or.inr (configMax_mem p.2 hfin.2 hc)))

/-- Shifting a nonzero configuration pair preserves nonzeroness. -/
theorem shiftPair_ne_zero (k : ℤ) {p : BinConfigPair} (hne : p ≠ (zeroConfig, zeroConfig)) :
    shiftPair k p ≠ (zeroConfig, zeroConfig) := by
  intro h
  apply hne
  apply (shiftPairEquiv k).injective
  rw [shiftPairEquiv_apply, h]
  ext i <;> rfl

/-- Left-shifting by `k` translates `pairMin` by `-k`: $\min \sigma^k(\vec{c}) = \min \vec{c} - k$.
-/
@[simp]
theorem pairMin_shiftPair (k : ℤ) {p : BinConfigPair} (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) :
    pairMin (shiftPair k p) (isFinitePair_shiftPair k hfin) (shiftPair_ne_zero k hne) =
      pairMin p hfin hne - k := by
  apply le_antisymm
  · apply pairMin_le
    simp only [mem_pairSupport, shiftPair_fst, shiftPair_snd, shiftConfig_apply, sub_add_cancel]
    exact pairMin_mem p hfin hne
  · have hmem := pairMin_mem (shiftPair k p) (isFinitePair_shiftPair k hfin)
      (shiftPair_ne_zero k hne)
    simp only [mem_pairSupport, shiftPair_fst, shiftPair_snd, shiftConfig_apply] at hmem
    have hle := pairMin_le hfin hne hmem
    omega

/-- Left-shifting by `k` translates `pairMax` by `-k`: $\max \sigma^k(\vec{c}) = \max \vec{c} - k$.
-/
@[simp]
theorem pairMax_shiftPair (k : ℤ) {p : BinConfigPair} (hfin : IsFinitePair p)
    (hne : p ≠ (zeroConfig, zeroConfig)) :
    pairMax (shiftPair k p) (isFinitePair_shiftPair k hfin) (shiftPair_ne_zero k hne) =
      pairMax p hfin hne - k := by
  apply le_antisymm
  · have hmem := pairMax_mem (shiftPair k p) (isFinitePair_shiftPair k hfin)
      (shiftPair_ne_zero k hne)
    simp only [mem_pairSupport, shiftPair_fst, shiftPair_snd, shiftConfig_apply] at hmem
    have hle := le_pairMax hfin hne hmem
    omega
  · apply le_pairMax
    simp only [mem_pairSupport, shiftPair_fst, shiftPair_snd, shiftConfig_apply, sub_add_cancel]
    exact pairMax_mem p hfin hne

/-- Minimum index of `nonBgSupport t q` when finite and nonempty. -/
noncomputable def nonBgMin (t : ℕ) (q : BinConfigPair) (hfin : (nonBgSupport t q).Finite)
    (hne : (nonBgSupport t q).Nonempty) : ℤ :=
  hfin.toFinset.min' ((Set.Finite.toFinset_nonempty hfin).mpr hne)

/-- Definitional expansion of `nonBgMin`. -/
theorem nonBgMin_def (t : ℕ) (q : BinConfigPair) (hfin : (nonBgSupport t q).Finite)
    (hne : (nonBgSupport t q).Nonempty) :
    nonBgMin t q hfin hne =
      hfin.toFinset.min' ((Set.Finite.toFinset_nonempty hfin).mpr hne) := rfl

/-- Maximum index of `nonBgSupport t q` when finite and nonempty. -/
noncomputable def nonBgMax (t : ℕ) (q : BinConfigPair) (hfin : (nonBgSupport t q).Finite)
    (hne : (nonBgSupport t q).Nonempty) : ℤ :=
  hfin.toFinset.max' ((Set.Finite.toFinset_nonempty hfin).mpr hne)

/-- Definitional expansion of `nonBgMax`. -/
theorem nonBgMax_def (t : ℕ) (q : BinConfigPair) (hfin : (nonBgSupport t q).Finite)
    (hne : (nonBgSupport t q).Nonempty) :
    nonBgMax t q hfin hne =
      hfin.toFinset.max' ((Set.Finite.toFinset_nonempty hfin).mpr hne) := rfl

/-- `nonBgMin` belongs to `nonBgSupport`. -/
theorem nonBgMin_mem (t : ℕ) (q : BinConfigPair) (hfin : (nonBgSupport t q).Finite)
    (hne : (nonBgSupport t q).Nonempty) :
    nonBgMin t q hfin hne ∈ nonBgSupport t q :=
  (Set.Finite.mem_toFinset hfin).mp
    (Finset.min'_mem hfin.toFinset ((Set.Finite.toFinset_nonempty hfin).mpr hne))

/-- `nonBgMax` belongs to `nonBgSupport`. -/
theorem nonBgMax_mem (t : ℕ) (q : BinConfigPair) (hfin : (nonBgSupport t q).Finite)
    (hne : (nonBgSupport t q).Nonempty) :
    nonBgMax t q hfin hne ∈ nonBgSupport t q :=
  (Set.Finite.mem_toFinset hfin).mp
    (Finset.max'_mem hfin.toFinset ((Set.Finite.toFinset_nonempty hfin).mpr hne))

/-- Every element of `nonBgSupport` is at least `nonBgMin`. -/
theorem nonBgMin_le {t : ℕ} {q : BinConfigPair} (hfin : (nonBgSupport t q).Finite)
    (hne : (nonBgSupport t q).Nonempty) {i : ℤ} (hi : i ∈ nonBgSupport t q) :
    nonBgMin t q hfin hne ≤ i :=
  Finset.min'_le hfin.toFinset i ((Set.Finite.mem_toFinset hfin).mpr hi)

/-- Every element of `nonBgSupport` is at most `nonBgMax`. -/
theorem le_nonBgMax {t : ℕ} {q : BinConfigPair} (hfin : (nonBgSupport t q).Finite)
    (hne : (nonBgSupport t q).Nonempty) {i : ℤ} (hi : i ∈ nonBgSupport t q) :
    i ≤ nonBgMax t q hfin hne :=
  Finset.le_max' hfin.toFinset i ((Set.Finite.mem_toFinset hfin).mpr hi)

/-! ### Periods, reduced period set $H$, and twin periods -/

/-- A natural number $p$ is a period for RESOCA 115 if there exists a finite configuration pair
whose minimal period under `resoca115` is $p$ (and $p > 0$). -/
def IsPeriod (p : ℕ) : Prop :=
  ∃ x : BinConfigPair, IsFinitePair x ∧ 0 < p ∧ Function.minimalPeriod resoca115 x = p

/-- Definitional expansion of `IsPeriod`. -/
theorem isPeriod_def (p : ℕ) :
    IsPeriod p ↔
      ∃ x : BinConfigPair, IsFinitePair x ∧ 0 < p ∧ Function.minimalPeriod resoca115 x = p :=
  Iff.rfl

/-- The set $\Pi$ of all periods of finite configurations for RESOCA 115. -/
def periodSet : Set ℕ := {p : ℕ | IsPeriod p}

/-- Definitional expansion of `periodSet`. -/
theorem periodSet_def : periodSet = {p : ℕ | IsPeriod p} := rfl

/-- Membership in `periodSet`. -/
@[simp, grind =]
theorem mem_periodSet {p : ℕ} : p ∈ periodSet ↔ IsPeriod p := Iff.rfl

/-- The reduced period set $H = \{k \in \mathbb{N} \mid 3k \text{ is a period of RESOCA 115}\}$. -/
def reducedPeriodSet : Set ℕ := {k : ℕ | IsPeriod (3 * k)}

/-- Definitional expansion of `reducedPeriodSet`. -/
theorem reducedPeriodSet_def : reducedPeriodSet = {k : ℕ | IsPeriod (3 * k)} := rfl

/-- Membership in `reducedPeriodSet`. -/
@[simp, grind =]
theorem mem_reducedPeriodSet {k : ℕ} : k ∈ reducedPeriodSet ↔ IsPeriod (3 * k) := Iff.rfl

/-- Two periods $p$ and $q$ are twin periods iff both are periods of RESOCA 115 and $q = p + 3$. -/
def AreTwinPeriods (p q : ℕ) : Prop :=
  IsPeriod p ∧ IsPeriod q ∧ q = p + 3

/-- Definitional expansion of `AreTwinPeriods`. -/
theorem areTwinPeriods_def (p q : ℕ) :
    AreTwinPeriods p q ↔ IsPeriod p ∧ IsPeriod q ∧ q = p + 3 := Iff.rfl

end Papers.arxiv_2606_13159
