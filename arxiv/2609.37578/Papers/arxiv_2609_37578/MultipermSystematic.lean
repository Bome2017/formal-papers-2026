module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu,
   Shuche Wang, "Order-Optimal Systematic Permutation Codes for Correcting t Deletions",
   arXiv:2609.37578 (v1), https://arxiv.org/abs/2609.37578. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37578.Basic
public import Papers.arxiv_2609_37578.InnerPID
public import Papers.arxiv_2609_37578.OuterChannel
public import Papers.arxiv_2609_37578.OuterCode
public import Papers.arxiv_2609_37578.SystematicPID
public import Papers.arxiv_2609_37578.SystematicSID
public import Papers.arxiv_2609_37578.MultipermBase
public import Papers.arxiv_2609_37578.MultipermInner
public import Papers.arxiv_2609_37578.MultipermChannel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Fixed-Composition Full-Systematic Multipermutation Codes

Formalizes the marker selection, mixed-radix syndrome indexing, systematic encoders and decoders,
and main theorem (`mp:thm:main`) of Section 5.5
(`General Fixed-Composition Full-Systematic Construction`) of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`),
building on the interleaving and outer-channel compatibility layer in `MultipermChannel`.

## Main declarations

- Marker parameters and mixed-radix syndrome indexing (`mp:eq:r-sid`, `mp:eq:r-pid`,
  `mp:con:encoder`): `mpSysSIDMarkers`, `mpSysPIDMarkers`, `mpSysSIDSyndromeIdx`,
  `mpSysSIDSyndromeOfIdx`, `mpSysPIDDirectSyndromeIdx`, `mpSysPIDDirectSyndromeOfIdx`,
  `mpSysPIDUseLift`, `mpSysPIDSpaceCard`, `mpSysPIDSyndromeIdx`,
  `mpSysPIDSyndromeIdx_fiber_corrects`.
- Outer capacity threshold (`mp:con:encoder`): `mpSysThreshold`,
  `mpInnerSIDSpaceCard_le_outerCodeClass`, `mpSysPIDSpaceCard_le_outerCodeClass`.
- Systematic multipermutation encoders, decoders, codebooks, and main theorem (`mp:con:encoder`,
  `mp:thm:main`, `eq:red_mp`): `mpSysSIDOuterVec`, `mpSysSIDEnc`, `mpSysSIDCode`,
  `isMPFullSystematic_mpSysSIDEnc`, `mpSysSIDDec`, `mpSysSIDDec_eq_some`,
  `mpSysSIDCode_isMPSIDCode`, `mpSysPIDOuterVec`, `mpSysPIDEnc`, `mpSysPIDCode`,
  `isMPFullSystematic_mpSysPIDEnc`, `mpSysPIDDec`, `mpSysPIDDec_eq_some`,
  `mpSysPIDCode_isMPPIDCode`, `mp_main_systematic`, `mp_main_systematic_nonvacuous`.

## Source correspondence

- `main_paper/multipermutation.tex` (`mp:subsec:systematic`, `mp:eq:r-sid`, `mp:eq:r-pid`,
  `mp:con:encoder`, `mp:thm:main`, `eq:red_mp`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37578

/-! ### 1. Marker Parameters and Mixed-Radix Syndrome Indexing (`mp:eq:r-sid`, `mp:eq:r-pid`) -/

/-- Number of redundancy markers $r_{\mathrm{SID}}(t) = 5t$ (`mp:eq:r-sid`). -/
def mpSysSIDMarkers (t : ℕ) : ℕ := 5 * t

lemma mpSysSIDMarkers_def (t : ℕ) : mpSysSIDMarkers t = 5 * t := by rfl

/-- Profile-adaptive PID marker count
$r_{\mathrm{PID}}(\boldsymbol m, t) = \min\{7t - 1, 5t + \varepsilon(\boldsymbol m) +
2\eta_t(\boldsymbol m)\}$ (`mp:eq:r-pid`). -/
def mpSysPIDMarkers {k : ℕ} (m : Fin k → ℕ) (t : ℕ) : ℕ :=
  min (7 * t - 1) (5 * t + hasSingletonClass m + 2 * maxVanishCard m t)

lemma mpSysPIDMarkers_def {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    mpSysPIDMarkers m t =
      min (7 * t - 1) (5 * t + hasSingletonClass m + 2 * maxVanishCard m t) := by rfl

lemma mpSysPIDMarkers_le {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    mpSysPIDMarkers m t ≤ 7 * t - 1 := by
  rw [mpSysPIDMarkers_def]
  exact min_le_left _ _

lemma two_mul_le_mpSysPIDMarkers {k : ℕ} (m : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t) :
    2 * t ≤ mpSysPIDMarkers m t := by
  rw [mpSysPIDMarkers_def]; omega

private lemma mul_add_div_mod' {a b q : ℕ} (hb : b < q) :
    (a * q + b) / q = a ∧ (a * q + b) % q = b :=
  ⟨by rw [mul_comm a q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero],
   by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb]⟩

/-- Mixed-radix integer index of `mpInnerSIDSyndrome` in $\{0, \dots, M_{\mathrm{SID}} - 1\}$
(`mp:con:encoder`). -/
def mpSysSIDSyndromeIdx {k : ℕ} (m : Fin k → ℕ) (t : ℕ)
    (γ : ZMod (profileLen m) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t))) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t)))) : ℕ :=
  let q₁ := twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t))
  (γ.1.val * q₁ + γ.2.1.val) * q₁ + γ.2.2.val

lemma mpSysSIDSyndromeIdx_def {k : ℕ} (m : Fin k → ℕ) (t : ℕ)
    (γ : ZMod (profileLen m) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t))) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t)))) :
    mpSysSIDSyndromeIdx m t γ =
      let q₁ := twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t))
      (γ.1.val * q₁ + γ.2.1.val) * q₁ + γ.2.2.val := by rfl

/-- Euclidean mixed-radix inverse of `mpSysSIDSyndromeIdx`. -/
def mpSysSIDSyndromeOfIdx {k : ℕ} (m : Fin k → ℕ) (t j : ℕ) :
    ZMod (profileLen m) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t))) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t))) :=
  let n := profileLen m
  let q₁ := twoStageQ1 (residualAmpK n t (mpInnerSIDL n t))
  let r₁ := j / q₁
  (((r₁ / q₁ : ℕ) : ZMod n), ((r₁ % q₁ : ℕ) : ZMod q₁), ((j % q₁ : ℕ) : ZMod q₁))

lemma mpSysSIDSyndromeOfIdx_def {k : ℕ} (m : Fin k → ℕ) (t j : ℕ) :
    mpSysSIDSyndromeOfIdx m t j =
      let n := profileLen m
      let q₁ := twoStageQ1 (residualAmpK n t (mpInnerSIDL n t))
      ((((j / q₁) / q₁ : ℕ) : ZMod n), (((j / q₁) % q₁ : ℕ) : ZMod q₁),
        ((j % q₁ : ℕ) : ZMod q₁)) := by rfl

theorem mpSysSIDSyndromeIdx_lt {k : ℕ} {m : Fin k → ℕ} (hn : 1 ≤ profileLen m) (t : ℕ)
    (γ : ZMod (profileLen m) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t))) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t)))) :
    mpSysSIDSyndromeIdx m t γ < mpInnerSIDSpaceCard m t := by
  have : NeZero (profileLen m) := ⟨by omega⟩
  let q₁ := twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t))
  have hq₁ : 0 < q₁ := (twoStageQ1_prime _).pos
  have : NeZero q₁ := ⟨hq₁.ne'⟩
  have h1 : γ.1.val * q₁ + γ.2.1.val < profileLen m * q₁ := by
    nlinarith [ZMod.val_lt γ.1, ZMod.val_lt γ.2.1]
  have hcard : mpInnerSIDSpaceCard m t = profileLen m * (q₁ * q₁) := by
    rw [← card_mpInnerSIDCodomain m t, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
  rw [mpSysSIDSyndromeIdx_def, hcard]
  dsimp only
  nlinarith [ZMod.val_lt γ.2.2]

@[simp]
theorem mpSysSIDSyndromeOfIdx_idx {k : ℕ} {m : Fin k → ℕ} (hn : 1 ≤ profileLen m) (t : ℕ)
    (γ : ZMod (profileLen m) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t))) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerSIDL (profileLen m) t)))) :
    mpSysSIDSyndromeOfIdx m t (mpSysSIDSyndromeIdx m t γ) = γ := by
  have : NeZero (profileLen m) := ⟨by omega⟩
  obtain ⟨hd₁, hm₁⟩ := mul_add_div_mod' (a := γ.1.val * _ + γ.2.1.val) (ZMod.val_lt γ.2.2)
  obtain ⟨hd₂, hm₂⟩ := mul_add_div_mod' (a := γ.1.val) (ZMod.val_lt γ.2.1)
  rw [mpSysSIDSyndromeOfIdx_def, mpSysSIDSyndromeIdx_def]
  dsimp only
  rw [hd₁, hm₁, hd₂, hm₂]
  simp only [ZMod.natCast_zmod_val]

theorem mpSysSIDSyndromeIdx_injective {k : ℕ} {m : Fin k → ℕ} (hn : 1 ≤ profileLen m) (t : ℕ) :
    Function.Injective (mpSysSIDSyndromeIdx m t) := fun _ _ h ↦ by
  have h' := congrArg (mpSysSIDSyndromeOfIdx m t) h
  rwa [mpSysSIDSyndromeOfIdx_idx hn, mpSysSIDSyndromeOfIdx_idx hn] at h'

/-- Mixed-radix integer index of `mpInnerPIDDirectSyndrome` in
$\{0, \dots, M_{\mathrm{PID,dir}} - 1\}$ (`mp:con:encoder`). -/
def mpSysPIDDirectSyndromeIdx {k : ℕ} (m : Fin k → ℕ) (t : ℕ)
    (γ : MPBasePIDRange m ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t))) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t)))) : ℕ :=
  let m₂ := mpBasePIDMod2 m
  let q₁ := twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t))
  ((γ.1.1.val * m₂ + γ.1.2.val) * q₁ + γ.2.1.val) * q₁ + γ.2.2.val

lemma mpSysPIDDirectSyndromeIdx_def {k : ℕ} (m : Fin k → ℕ) (t : ℕ)
    (γ : MPBasePIDRange m ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t))) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t)))) :
    mpSysPIDDirectSyndromeIdx m t γ =
      let m₂ := mpBasePIDMod2 m
      let q₁ := twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t))
      ((γ.1.1.val * m₂ + γ.1.2.val) * q₁ + γ.2.1.val) * q₁ + γ.2.2.val := by rfl

/-- Euclidean mixed-radix inverse of `mpSysPIDDirectSyndromeIdx`. -/
def mpSysPIDDirectSyndromeOfIdx {k : ℕ} (m : Fin k → ℕ) (t j : ℕ) :
    MPBasePIDRange m ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t))) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t))) :=
  let n := profileLen m
  let m₂ := mpBasePIDMod2 m
  let q₁ := twoStageQ1 (residualAmpK n t (mpInnerPIDDirectL m t))
  let r₁ := j / q₁
  let r₂ := r₁ / q₁
  ((((r₂ / m₂ : ℕ) : ZMod n), ((r₂ % m₂ : ℕ) : ZMod m₂)),
    ((r₁ % q₁ : ℕ) : ZMod q₁), ((j % q₁ : ℕ) : ZMod q₁))

lemma mpSysPIDDirectSyndromeOfIdx_def {k : ℕ} (m : Fin k → ℕ) (t j : ℕ) :
    mpSysPIDDirectSyndromeOfIdx m t j =
      let n := profileLen m
      let m₂ := mpBasePIDMod2 m
      let q₁ := twoStageQ1 (residualAmpK n t (mpInnerPIDDirectL m t))
      let r₁ := j / q₁
      let r₂ := r₁ / q₁
      ((((r₂ / m₂ : ℕ) : ZMod n), ((r₂ % m₂ : ℕ) : ZMod m₂)),
        ((r₁ % q₁ : ℕ) : ZMod q₁), ((j % q₁ : ℕ) : ZMod q₁)) := by rfl

theorem mpSysPIDDirectSyndromeIdx_lt {k : ℕ} {m : Fin k → ℕ} (hn : 1 ≤ profileLen m) (t : ℕ)
    (γ : MPBasePIDRange m ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t))) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t)))) :
    mpSysPIDDirectSyndromeIdx m t γ < mpInnerPIDDirectSpaceCard m t := by
  have : NeZero (profileLen m) := ⟨by omega⟩
  let m₂ := mpBasePIDMod2 m
  let q₁ := twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t))
  have hm₂ : 0 < m₂ := NeZero.pos m₂
  have hq₁ : 0 < q₁ := (twoStageQ1_prime _).pos
  have : NeZero q₁ := ⟨hq₁.ne'⟩
  have h1 : γ.1.1.val * m₂ + γ.1.2.val < profileLen m * m₂ := by
    nlinarith [ZMod.val_lt γ.1.1, ZMod.val_lt γ.1.2]
  have h2 : (γ.1.1.val * m₂ + γ.1.2.val) * q₁ + γ.2.1.val < profileLen m * m₂ * q₁ := by
    nlinarith [ZMod.val_lt γ.2.1]
  have hcard : mpInnerPIDDirectSpaceCard m t = profileLen m * m₂ * (q₁ * q₁) := by
    rw [← card_mpInnerPIDDirectCodomain m t, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, mul_assoc (profileLen m) m₂]
  rw [mpSysPIDDirectSyndromeIdx_def, hcard]
  dsimp only
  nlinarith [ZMod.val_lt γ.2.2]

@[simp]
theorem mpSysPIDDirectSyndromeOfIdx_idx {k : ℕ} {m : Fin k → ℕ} (hn : 1 ≤ profileLen m) (t : ℕ)
    (γ : MPBasePIDRange m ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t))) ×
      ZMod (twoStageQ1 (residualAmpK (profileLen m) t (mpInnerPIDDirectL m t)))) :
    mpSysPIDDirectSyndromeOfIdx m t (mpSysPIDDirectSyndromeIdx m t γ) = γ := by
  have : NeZero (profileLen m) := ⟨by omega⟩
  obtain ⟨hd₁, hm₁⟩ := mul_add_div_mod'
    (a := (γ.1.1.val * mpBasePIDMod2 m + γ.1.2.val) * _ + γ.2.1.val) (ZMod.val_lt γ.2.2)
  obtain ⟨hd₂, hm₂⟩ := mul_add_div_mod'
    (a := γ.1.1.val * mpBasePIDMod2 m + γ.1.2.val) (ZMod.val_lt γ.2.1)
  obtain ⟨hd₃, hm₃⟩ := mul_add_div_mod' (a := γ.1.1.val) (ZMod.val_lt γ.1.2)
  rw [mpSysPIDDirectSyndromeOfIdx_def, mpSysPIDDirectSyndromeIdx_def]
  dsimp only
  rw [hd₁, hm₁, hd₂, hm₂, hd₃, hm₃]
  simp only [ZMod.natCast_zmod_val]

theorem mpSysPIDDirectSyndromeIdx_injective {k : ℕ} {m : Fin k → ℕ} (hn : 1 ≤ profileLen m)
    (t : ℕ) : Function.Injective (mpSysPIDDirectSyndromeIdx m t) := fun _ _ h ↦ by
  have h' := congrArg (mpSysPIDDirectSyndromeOfIdx m t) h
  rwa [mpSysPIDDirectSyndromeOfIdx_idx hn, mpSysPIDDirectSyndromeOfIdx_idx hn] at h'

/-- Branch predicate selecting the lifted PID syndrome when $7t - 1 \le 5t + \varepsilon + 2\eta_t$
and the direct PID syndrome otherwise (`mp:eq:r-pid`, `mp:con:encoder`). -/
def mpSysPIDUseLift {k : ℕ} (m : Fin k → ℕ) (t : ℕ) : Prop :=
  7 * t - 1 ≤ 5 * t + hasSingletonClass m + 2 * maxVanishCard m t

lemma mpSysPIDUseLift_def {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    mpSysPIDUseLift m t =
      (7 * t - 1 ≤ 5 * t + hasSingletonClass m + 2 * maxVanishCard m t) := by rfl

lemma mpSysPIDUseLift_iff {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    mpSysPIDUseLift m t ↔
      7 * t - 1 ≤ 5 * t + hasSingletonClass m + 2 * maxVanishCard m t := by rfl

instance instDecidableMPSysPIDUseLift {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    Decidable (mpSysPIDUseLift m t) := by
  rw [mpSysPIDUseLift_def]
  exact inferInstance

/-- Ambient syndrome-space cardinality $M_{\mathrm{PID}}(\boldsymbol m, t)$ of the selected inner
PID syndrome (`mp:con:encoder`). -/
def mpSysPIDSpaceCard {k : ℕ} (m : Fin k → ℕ) (t : ℕ) : ℕ :=
  if mpSysPIDUseLift m t then innerPIDSpaceCard (profileLen m) t
  else mpInnerPIDDirectSpaceCard m t

lemma mpSysPIDSpaceCard_def {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    mpSysPIDSpaceCard m t =
      if mpSysPIDUseLift m t then innerPIDSpaceCard (profileLen m) t
      else mpInnerPIDDirectSpaceCard m t := by rfl

/-- Selected mixed-radix PID syndrome index $j \in \{0, \dots, M_{\mathrm{PID}} - 1\}$
(`mp:con:encoder`). -/
noncomputable def mpSysPIDSyndromeIdx {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (x : MultiPerm m) : ℕ :=
  if mpSysPIDUseLift m t then
    pidSyndromeIdx (profileLen m) t (mpInnerPIDLiftSyndrome m t x)
  else
    mpSysPIDDirectSyndromeIdx m t (mpInnerPIDDirectSyndrome m t x)

lemma mpSysPIDSyndromeIdx_def {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (x : MultiPerm m) :
    mpSysPIDSyndromeIdx m t x =
      if mpSysPIDUseLift m t then
        pidSyndromeIdx (profileLen m) t (mpInnerPIDLiftSyndrome m t x)
      else
        mpSysPIDDirectSyndromeIdx m t (mpInnerPIDDirectSyndrome m t x) := by rfl

theorem mpSysPIDSyndromeIdx_lt {k : ℕ} {m : Fin k → ℕ} (hn : 1 ≤ profileLen m) (t : ℕ)
    (x : MultiPerm m) : mpSysPIDSyndromeIdx m t x < mpSysPIDSpaceCard m t := by
  rw [mpSysPIDSyndromeIdx_def, mpSysPIDSpaceCard_def]
  split_ifs
  · exact pidSyndromeIdx_lt hn _
  · exact mpSysPIDDirectSyndromeIdx_lt hn t _

/-- Every fiber of `mpSysPIDSyndromeIdx` corrects up to $t$ multipermutation PIDs. -/
theorem mpSysPIDSyndromeIdx_fiber_corrects {k : ℕ} {m : Fin k → ℕ}
    (hm : ∀ a : Fin k, 1 ≤ m a) {t : ℕ} (ht : 1 ≤ t) (hn : t < profileLen m) (j : ℕ) :
    IsMPPIDCode m t
      (Finset.univ.filter fun x : MultiPerm m ↦ mpSysPIDSyndromeIdx m t x = j) := by
  intro x hx x' hx' hne
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    mpSysPIDSyndromeIdx_def] at hx hx'
  by_cases hlift : mpSysPIDUseLift m t
  · simp only [hlift, ↓reduceIte] at hx hx'
    have hsyn := pidSyndromeIdx_injective (by omega) (hx.trans hx'.symm)
    exact mpInnerPIDLiftSyndrome_fiber_corrects m ht hn (mpInnerPIDLiftSyndrome m t x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsyn.symm⟩) hne
  · simp only [hlift, ↓reduceIte] at hx hx'
    have hsyn := mpSysPIDDirectSyndromeIdx_injective (by omega) t (hx.trans hx'.symm)
    exact mpInnerPIDDirectSyndrome_fiber_corrects m hm ht hn (mpInnerPIDDirectSyndrome m t x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsyn.symm⟩) hne

/-! ### 2. Outer Capacity Threshold (`mp:con:encoder`) -/

/-- Profile-independent threshold $N_0(t)$ depending only on $t$, guaranteeing outer-code capacity
$|\mathcal{A}_{n,r,t}| \ge M_{\mathsf{x}}$ in both SID and PID channels (`mp:con:encoder`). -/
def mpSysThreshold (t : ℕ) : ℕ :=
  let maxBQ := (Finset.range (7 * t)).sup fun r ↦ outerColorCount r t * outerMomentConst r t
  max (systematicPIDThreshold t)
    (max (64 * (t.factorial) ^ 2 * outerColorCount (5 * t) t * outerMomentConst (5 * t) t)
      (64 * ((t + 1) * t.factorial) ^ 2 * maxBQ))

lemma mpSysThreshold_def (t : ℕ) :
    mpSysThreshold t =
      let maxBQ := (Finset.range (7 * t)).sup fun r ↦ outerColorCount r t * outerMomentConst r t
      max (systematicPIDThreshold t)
        (max (64 * (t.factorial) ^ 2 * outerColorCount (5 * t) t * outerMomentConst (5 * t) t)
          (64 * ((t + 1) * t.factorial) ^ 2 * maxBQ)) := by rfl

private lemma t_lt_of_mpSysThreshold {n t : ℕ} (hn : mpSysThreshold t ≤ n) : t < n := by
  rw [mpSysThreshold_def] at hn
  have h1 : systematicPIDThreshold t ≤ n := (le_max_left _ _).trans hn
  rw [systematicPIDThreshold_def] at h1
  have h2 : t + 1 ≤ n := (le_max_left _ _).trans h1
  omega

/-- For $1 \le t$ and $N_0(t) \le n$, $M_{\mathrm{SID}} \le |\mathcal{A}_{n, 5t, t}|$. -/
theorem mpInnerSIDSpaceCard_le_outerCodeClass {k : ℕ} (m : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hn : mpSysThreshold t ≤ profileLen m) :
    mpInnerSIDSpaceCard m t ≤ (outerCodeClass (profileLen m) (5 * t) t).card := by
  let n := profileLen m
  set BQ := outerColorCount (5 * t) t * outerMomentConst (5 * t) t
  have hBQ_pos : 0 < BQ := Nat.mul_pos (outerColorCount_pos _ _) (outerMomentConst_pos _ _)
  have htn : t < n := t_lt_of_mpSysThreshold hn
  have hC : 64 * (t.factorial) ^ 2 * BQ ≤ n := by
    have hn' := hn
    rw [mpSysThreshold_def] at hn'
    have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans hn')
    simpa [BQ, mul_assoc] using h1
  have hM : mpInnerSIDSpaceCard m t ≤ 64 * (t.factorial) ^ 2 * n ^ (4 * t - 1) :=
    (mpInnerSIDSpaceCard_lt m ht htn).le
  have hA := card_outerCodeClass_ge_nat (n := n) (r := 5 * t) (t := t) (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ hBQ_pos
  calc BQ * mpInnerSIDSpaceCard m t
      ≤ BQ * (64 * (t.factorial) ^ 2 * n ^ (4 * t - 1)) := Nat.mul_le_mul_left _ hM
    _ = (64 * (t.factorial) ^ 2 * BQ) * n ^ (4 * t - 1) := by ring
    _ ≤ n * n ^ (4 * t - 1) := Nat.mul_le_mul_right _ hC
    _ = n ^ ((4 * t - 1) + 1) := by rw [pow_succ']
    _ ≤ (n + 1) ^ ((4 * t - 1) + 1) := Nat.pow_le_pow_left (Nat.le_succ n) _
    _ = (n + 1) ^ (5 * t - t) := by congr 1; omega
    _ ≤ BQ * (outerCodeClass n (5 * t) t).card := hA

/-- For $1 \le t$, positive profile $\boldsymbol m$, and $N_0(t) \le n$,
$M_{\mathrm{PID}}(\boldsymbol m, t) \le
|\mathcal{A}_{n, r_{\mathrm{PID}}(\boldsymbol m, t), t}|$. -/
theorem mpSysPIDSpaceCard_le_outerCodeClass {k : ℕ} {m : Fin k → ℕ}
    (hm : ∀ a : Fin k, 1 ≤ m a) {t : ℕ} (ht : 1 ≤ t) (hn : mpSysThreshold t ≤ profileLen m) :
    mpSysPIDSpaceCard m t ≤
      (outerCodeClass (profileLen m) (mpSysPIDMarkers m t) t).card := by
  let n := profileLen m
  rw [mpSysPIDSpaceCard_def]
  by_cases hlift : mpSysPIDUseLift m t
  · simp only [hlift, ↓reduceIte]
    have hlift' := (mpSysPIDUseLift_iff m t).mp hlift
    have hr : mpSysPIDMarkers m t = 7 * t - 1 := by
      rw [mpSysPIDMarkers_def]
      exact Nat.min_eq_left hlift'
    have hn_sys : systematicPIDThreshold t ≤ n := by
      have hn' := hn
      rw [mpSysThreshold_def] at hn'
      exact (le_max_left _ _).trans hn'
    rw [hr, ← pidOuterClass_def]
    exact innerPIDSpaceCard_le_card_pidOuterClass ht hn_sys
  · simp only [hlift, ↓reduceIte]
    have hlift' : ¬ (7 * t - 1 ≤ 5 * t + hasSingletonClass m + 2 * maxVanishCard m t) :=
      fun h ↦ hlift ((mpSysPIDUseLift_iff m t).mpr h)
    let r := mpSysPIDMarkers m t
    have hr_eq : r = 5 * t + hasSingletonClass m + 2 * maxVanishCard m t := by
      dsimp only [r]
      rw [mpSysPIDMarkers_def]
      exact Nat.min_eq_right (le_of_not_ge hlift')
    have hr_lt : r < 7 * t := (mpSysPIDMarkers_le m t).trans_lt (by omega)
    set BQ := outerColorCount r t * outerMomentConst r t
    have hBQ_pos : 0 < BQ := Nat.mul_pos (outerColorCount_pos r t) (outerMomentConst_pos r t)
    have hBQ_le : BQ ≤ (Finset.range (7 * t)).sup
        fun s ↦ outerColorCount s t * outerMomentConst s t :=
      Finset.le_sup (f := fun s ↦ outerColorCount s t * outerMomentConst s t)
        (Finset.mem_range.mpr hr_lt)
    have hC : 64 * ((t + 1) * t.factorial) ^ 2 * BQ ≤ n := by
      have h1 : 64 * ((t + 1) * t.factorial) ^ 2 *
          ((Finset.range (7 * t)).sup fun s ↦ outerColorCount s t * outerMomentConst s t) ≤ n := by
        have hn' := hn
        rw [mpSysThreshold_def] at hn'
        exact (le_max_right _ _).trans ((le_max_right _ _).trans hn')
      exact (Nat.mul_le_mul_left _ hBQ_le).trans h1
    have htn : t < n := t_lt_of_mpSysThreshold hn
    have hM : mpInnerPIDDirectSpaceCard m t ≤
        64 * ((t + 1) * t.factorial) ^ 2 *
          n ^ (4 * t - 1 + hasSingletonClass m + 2 * maxVanishCard m t) :=
      (mpInnerPIDDirectSpaceCard_lt m hm ht htn).1.le.trans
        (mpInnerPIDDirectSpaceCard_lt m hm ht htn).2
    have hA := card_outerCodeClass_ge_nat (n := n) (r := r) (t := t) (by omega)
    refine Nat.le_of_mul_le_mul_left ?_ hBQ_pos
    calc BQ * mpInnerPIDDirectSpaceCard m t
        ≤ BQ * (64 * ((t + 1) * t.factorial) ^ 2 *
            n ^ (4 * t - 1 + hasSingletonClass m + 2 * maxVanishCard m t)) :=
          Nat.mul_le_mul_left _ hM
      _ = (64 * ((t + 1) * t.factorial) ^ 2 * BQ) *
            n ^ (4 * t - 1 + hasSingletonClass m + 2 * maxVanishCard m t) := by ring
      _ ≤ n * n ^ (4 * t - 1 + hasSingletonClass m + 2 * maxVanishCard m t) :=
          Nat.mul_le_mul_right _ hC
      _ = n ^ ((4 * t - 1 + hasSingletonClass m + 2 * maxVanishCard m t) + 1) := by rw [pow_succ']
      _ ≤ (n + 1) ^ ((4 * t - 1 + hasSingletonClass m + 2 * maxVanishCard m t) + 1) :=
          Nat.pow_le_pow_left (Nat.le_succ n) _
      _ = (n + 1) ^ (r - t) := by congr 1; omega
      _ ≤ BQ * (outerCodeClass n r t).card := hA

/-! ### 3. Systematic Encoders, Decoders, and Main Theorem (`mp:con:encoder`, `mp:thm:main`) -/

/-- Unranked outer vector $z_{\mathrm{SID}}^{(j)} \in \mathcal{A}_{n, 5t, t}$ for `mpSysSIDEnc`
(`mp:con:encoder`). -/
noncomputable def mpSysSIDOuterVec {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (x : MultiPerm m) :
    Fin (5 * t) → Fin (profileLen m + 1) :=
  let A := outerCodeClass (profileLen m) (5 * t) t
  let j := mpSysSIDSyndromeIdx m t (mpInnerSIDSyndrome m t x)
  if hj : j < A.card then unrankOuterVec A j hj else fun _ ↦ 0

lemma mpSysSIDOuterVec_def {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (x : MultiPerm m) :
    mpSysSIDOuterVec m t x =
      let A := outerCodeClass (profileLen m) (5 * t) t
      let j := mpSysSIDSyndromeIdx m t (mpInnerSIDSyndrome m t x)
      if hj : j < A.card then unrankOuterVec A j hj else fun _ ↦ 0 := by rfl

/-- Full-systematic multipermutation $t$-SID encoder
$\mathrm{Enc}^{\mathrm{SID}}_{\boldsymbol m, t}$ (`mp:con:encoder`). -/
noncomputable def mpSysSIDEnc {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (x : MultiPerm m) :
    MultiPerm (augmentProfile m (5 * t)) :=
  interleaveMP (mpSysSIDOuterVec m t x) x

lemma mpSysSIDEnc_def {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (x : MultiPerm m) :
    mpSysSIDEnc m t x = interleaveMP (mpSysSIDOuterVec m t x) x := by rfl

/-- Full-systematic multipermutation $t$-SID codebook (`mp:thm:main` (i)). -/
noncomputable def mpSysSIDCode {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    Finset (MultiPerm (augmentProfile m (5 * t))) :=
  Finset.univ.image (mpSysSIDEnc m t)

lemma mpSysSIDCode_def {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    mpSysSIDCode m t = Finset.univ.image (mpSysSIDEnc m t) := by rfl

theorem isMPFullSystematic_mpSysSIDEnc {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    IsMPFullSystematic (mpSysSIDEnc m t) := by
  rw [show mpSysSIDEnc m t = fun x ↦ interleaveMP (mpSysSIDOuterVec m t x) x from
    funext (mpSysSIDEnc_def m t)]
  exact isMPFullSystematic_interleaveMP (mpSysSIDOuterVec m t)

/-- Explicit systematic multipermutation SID decoder (`mp:subsec:systematic`). -/
noncomputable def mpSysSIDDec {k : ℕ} (m : Fin k → ℕ) (t : ℕ)
    (y : List (Fin (k + 5 * t))) : Option (MultiPerm m) :=
  let n := profileLen m
  let A := outerCodeClass n (5 * t) t
  match outerDictLookup t A (sidOuterProject n (5 * t) (mpToStableOuter k y)) with
  | none => none
  | some z =>
    let j := rankOuterVec A z
    if j < mpInnerSIDSpaceCard m t then
      let γ := mpSysSIDSyndromeOfIdx m t j
      let yd := mpExtractDataSID k (5 * t) y
      residualAmpDecode .sid m t (mpInnerSIDL n t) (n - yd.length)
        (fun u ↦ mpVTSyndrome u.1) yd γ
    else none

lemma mpSysSIDDec_def {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (y : List (Fin (k + 5 * t))) :
    mpSysSIDDec m t y =
      let n := profileLen m
      let A := outerCodeClass n (5 * t) t
      match outerDictLookup t A (sidOuterProject n (5 * t) (mpToStableOuter k y)) with
      | none => none
      | some z =>
        let j := rankOuterVec A z
        if j < mpInnerSIDSpaceCard m t then
          let yd := mpExtractDataSID k (5 * t) y
          residualAmpDecode .sid m t (mpInnerSIDL n t) (n - yd.length)
            (fun u ↦ mpVTSyndrome u.1) yd (mpSysSIDSyndromeOfIdx m t j)
        else none := by rfl

private lemma mpSysSIDOuterVec_mem_and_rank {k : ℕ} (m : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hn : mpSysThreshold t ≤ profileLen m) (x : MultiPerm m) :
    mpSysSIDOuterVec m t x ∈ outerCodeClass (profileLen m) (5 * t) t ∧
      rankOuterVec (outerCodeClass (profileLen m) (5 * t) t) (mpSysSIDOuterVec m t x) =
        mpSysSIDSyndromeIdx m t (mpInnerSIDSyndrome m t x) := by
  have htn : t < profileLen m := t_lt_of_mpSysThreshold hn
  have hj : mpSysSIDSyndromeIdx m t (mpInnerSIDSyndrome m t x) <
      (outerCodeClass (profileLen m) (5 * t) t).card :=
    (mpSysSIDSyndromeIdx_lt (by omega) t _).trans_le
      (mpInnerSIDSpaceCard_le_outerCodeClass m ht hn)
  rw [mpSysSIDOuterVec_def]
  simp only [hj, ↓reduceDIte]
  exact ⟨unrankOuterVec_mem _ _ _, rankOuterVec_unrankOuterVec _ _ _⟩

/-- Exact recovery of `mpSysSIDDec` on any up-to-$t$ SID descendant (`mp:thm:main` (i)). -/
theorem mpSysSIDDec_eq_some {k : ℕ} (m : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hn : mpSysThreshold t ≤ profileLen m) (x : MultiPerm m) {y : List (Fin (k + 5 * t))}
    (hy : y ∈ mpSIDDescendantsLe t (mpSysSIDEnc m t x).1) :
    mpSysSIDDec m t y = some x := by
  have htn : t < profileLen m := t_lt_of_mpSysThreshold hn
  obtain ⟨hz, hrank⟩ := mpSysSIDOuterVec_mem_and_rank m ht hn x
  have hy' : y ∈ mpSIDDescendantsLe t (interleaveMP (mpSysSIDOuterVec m t x) x).1 :=
    mpSysSIDEnc_def m t x ▸ hy
  have hlook := outerDictLookup_mpSID_eq_some (by omega) hz x hy'
  have hj_lt : rankOuterVec (outerCodeClass (profileLen m) (5 * t) t)
      (mpSysSIDOuterVec m t x) < mpInnerSIDSpaceCard m t :=
    hrank ▸ mpSysSIDSyndromeIdx_lt (by omega) t _
  have hγ : mpSysSIDSyndromeOfIdx m t
      (rankOuterVec (outerCodeClass (profileLen m) (5 * t) t) (mpSysSIDOuterVec m t x)) =
      mpInnerSIDSyndrome m t x :=
    hrank ▸ mpSysSIDSyndromeOfIdx_idx (by omega) t _
  obtain ⟨δ, hδ, hyd⟩ := mem_mpSIDDescendantsLe_iff.mp
    (mpExtractDataSID_mem_mpSIDDescendantsLe _ x hy')
  have hlen : profileLen m - (mpExtractDataSID k (5 * t) y).length = δ := by
    have hl := length_mem_mpSIDDescendantsExact hyd; omega
  rw [mpSysSIDDec_def]
  dsimp only
  rw [hlook]
  simp only [hj_lt, ↓reduceIte, hγ, hlen]
  exact residualAmpDecode_eq_some .sid m (by omega) (le_of_lt htn) hδ
    (fun u ↦ mpVTSyndrome u.1)
    (fun a w ↦ card_mpSID_residual_parents_le m ht (le_of_lt htn) w a) x hyd

/-- Error-correction property `IsMPSIDCode` for `mpSysSIDCode` (`mp:thm:main` (i)). -/
theorem mpSysSIDCode_isMPSIDCode {k : ℕ} (m : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hn : mpSysThreshold t ≤ profileLen m) :
    IsMPSIDCode (augmentProfile m (5 * t)) t (mpSysSIDCode m t) := by
  intro c₁ hc₁ c₂ hc₂ hne
  rw [mpSysSIDCode_def] at hc₁ hc₂
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hc₁
  obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hc₂
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  have heq := Option.some.inj
    ((mpSysSIDDec_eq_some m ht hn x₁ hy₁).symm.trans (mpSysSIDDec_eq_some m ht hn x₂ hy₂))
  exact hne (congrArg (mpSysSIDEnc m t) heq)

/-- Unranked outer vector $z_{\mathrm{PID}}^{(j)} \in \mathcal{A}_{n, r_{\mathrm{PID}}, t}$ for
`mpSysPIDEnc` (`mp:con:encoder`). -/
noncomputable def mpSysPIDOuterVec {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (x : MultiPerm m) :
    Fin (mpSysPIDMarkers m t) → Fin (profileLen m + 1) :=
  let A := outerCodeClass (profileLen m) (mpSysPIDMarkers m t) t
  let j := mpSysPIDSyndromeIdx m t x
  if hj : j < A.card then unrankOuterVec A j hj else fun _ ↦ 0

lemma mpSysPIDOuterVec_def {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (x : MultiPerm m) :
    mpSysPIDOuterVec m t x =
      let A := outerCodeClass (profileLen m) (mpSysPIDMarkers m t) t
      let j := mpSysPIDSyndromeIdx m t x
      if hj : j < A.card then unrankOuterVec A j hj else fun _ ↦ 0 := by rfl

/-- Full-systematic multipermutation $t$-PID encoder
$\mathrm{Enc}^{\mathrm{PID}}_{\boldsymbol m, t}$ (`mp:con:encoder`). -/
noncomputable def mpSysPIDEnc {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (x : MultiPerm m) :
    MultiPerm (augmentProfile m (mpSysPIDMarkers m t)) :=
  interleaveMP (mpSysPIDOuterVec m t x) x

lemma mpSysPIDEnc_def {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (x : MultiPerm m) :
    mpSysPIDEnc m t x = interleaveMP (mpSysPIDOuterVec m t x) x := by rfl

/-- Full-systematic multipermutation $t$-PID codebook (`mp:thm:main` (ii)). -/
noncomputable def mpSysPIDCode {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    Finset (MultiPerm (augmentProfile m (mpSysPIDMarkers m t))) :=
  Finset.univ.image (mpSysPIDEnc m t)

lemma mpSysPIDCode_def {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    mpSysPIDCode m t = Finset.univ.image (mpSysPIDEnc m t) := by rfl

theorem isMPFullSystematic_mpSysPIDEnc {k : ℕ} (m : Fin k → ℕ) (t : ℕ) :
    IsMPFullSystematic (mpSysPIDEnc m t) := by
  rw [show mpSysPIDEnc m t = fun x ↦ interleaveMP (mpSysPIDOuterVec m t x) x from
    funext (mpSysPIDEnc_def m t)]
  exact isMPFullSystematic_interleaveMP (mpSysPIDOuterVec m t)

/-- Explicit systematic multipermutation PID decoder (`mp:subsec:systematic`). -/
noncomputable def mpSysPIDDec {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (y : List ℕ) :
    Option (MultiPerm m) :=
  let n := profileLen m
  let r := mpSysPIDMarkers m t
  let A := outerCodeClass n r t
  match outerDictLookup t A (thetaProj n y.stdPerm) with
  | none => none
  | some z =>
    let j := rankOuterVec A z
    if j < mpSysPIDSpaceCard m t then
      let cands :=
        (List.finRange (Fintype.card (MultiPerm m))).map (multiPermLexRankEquiv m).symm
      cands.find? fun x' ↦
        decide (y ∈ mpPIDDescendantsLe t (interleaveMP z x').1 ∧
          if mpSysPIDUseLift m t then
            mpInnerPIDLiftSyndrome m t x' = pidSyndromeOfIdx n t j
          else
            mpInnerPIDDirectSyndrome m t x' = mpSysPIDDirectSyndromeOfIdx m t j)
    else none

lemma mpSysPIDDec_def {k : ℕ} (m : Fin k → ℕ) (t : ℕ) (y : List ℕ) :
    mpSysPIDDec m t y =
      let n := profileLen m
      let r := mpSysPIDMarkers m t
      let A := outerCodeClass n r t
      match outerDictLookup t A (thetaProj n y.stdPerm) with
      | none => none
      | some z =>
        let j := rankOuterVec A z
        if j < mpSysPIDSpaceCard m t then
          ((List.finRange (Fintype.card (MultiPerm m))).map
            (multiPermLexRankEquiv m).symm).find? fun x' ↦
            decide (y ∈ mpPIDDescendantsLe t (interleaveMP z x').1 ∧
              if mpSysPIDUseLift m t then
                mpInnerPIDLiftSyndrome m t x' = pidSyndromeOfIdx n t j
              else
                mpInnerPIDDirectSyndrome m t x' = mpSysPIDDirectSyndromeOfIdx m t j)
        else none := by rfl

private lemma mpSysPIDOuterVec_mem_and_rank {k : ℕ} {m : Fin k → ℕ}
    (hm : ∀ a : Fin k, 1 ≤ m a) {t : ℕ} (ht : 1 ≤ t) (hn : mpSysThreshold t ≤ profileLen m)
    (x : MultiPerm m) :
    mpSysPIDOuterVec m t x ∈ outerCodeClass (profileLen m) (mpSysPIDMarkers m t) t ∧
      rankOuterVec (outerCodeClass (profileLen m) (mpSysPIDMarkers m t) t)
          (mpSysPIDOuterVec m t x) =
        mpSysPIDSyndromeIdx m t x := by
  have htn : t < profileLen m := t_lt_of_mpSysThreshold hn
  have hj : mpSysPIDSyndromeIdx m t x <
      (outerCodeClass (profileLen m) (mpSysPIDMarkers m t) t).card :=
    (mpSysPIDSyndromeIdx_lt (by omega) t x).trans_le
      (mpSysPIDSpaceCard_le_outerCodeClass hm ht hn)
  rw [mpSysPIDOuterVec_def]
  simp only [hj, ↓reduceDIte]
  exact ⟨unrankOuterVec_mem _ _ _, rankOuterVec_unrankOuterVec _ _ _⟩

private lemma mpSysPID_syndrome_match_iff {k : ℕ} {m : Fin k → ℕ} (hn : 1 ≤ profileLen m)
    (t : ℕ) (x' x : MultiPerm m) :
    (if mpSysPIDUseLift m t then
        mpInnerPIDLiftSyndrome m t x' =
          pidSyndromeOfIdx (profileLen m) t (mpSysPIDSyndromeIdx m t x)
      else
        mpInnerPIDDirectSyndrome m t x' =
          mpSysPIDDirectSyndromeOfIdx m t (mpSysPIDSyndromeIdx m t x)) ↔
      mpSysPIDSyndromeIdx m t x' = mpSysPIDSyndromeIdx m t x := by
  rw [mpSysPIDSyndromeIdx_def m t x', mpSysPIDSyndromeIdx_def m t x]
  by_cases hlift : mpSysPIDUseLift m t
  · simp only [hlift, ↓reduceIte, pidSyndromeOfIdx_pidSyndromeIdx hn]
    exact (pidSyndromeIdx_injective hn).eq_iff.symm
  · simp only [hlift, ↓reduceIte, mpSysPIDDirectSyndromeOfIdx_idx hn]
    exact (mpSysPIDDirectSyndromeIdx_injective hn t).eq_iff.symm

/-- Exact recovery of `mpSysPIDDec` on any up-to-$t$ PID descendant (`mp:thm:main` (ii)). -/
theorem mpSysPIDDec_eq_some {k : ℕ} {m : Fin k → ℕ} (hm : ∀ a : Fin k, 1 ≤ m a) {t : ℕ}
    (ht : 1 ≤ t) (hn : mpSysThreshold t ≤ profileLen m) (x : MultiPerm m) {y : List ℕ}
    (hy : y ∈ mpPIDDescendantsLe t (mpSysPIDEnc m t x).1) :
    mpSysPIDDec m t y = some x := by
  have htn : t < profileLen m := t_lt_of_mpSysThreshold hn
  obtain ⟨hz, hrank⟩ := mpSysPIDOuterVec_mem_and_rank hm ht hn x
  set z := mpSysPIDOuterVec m t x
  have hy' : y ∈ mpPIDDescendantsLe t (interleaveMP z x).1 := mpSysPIDEnc_def m t x ▸ hy
  have hlook := outerDictLookup_mpPID_eq_some (two_mul_le_mpSysPIDMarkers m ht) hz x hy'
  have hj_lt : mpSysPIDSyndromeIdx m t x < mpSysPIDSpaceCard m t :=
    mpSysPIDSyndromeIdx_lt (by omega) t x
  let Lx := (List.finRange (Fintype.card (MultiPerm m))).map (multiPermLexRankEquiv m).symm
  let P : MultiPerm m → Bool := fun x' ↦
    decide (y ∈ mpPIDDescendantsLe t (interleaveMP z x').1 ∧
      if mpSysPIDUseLift m t then
        mpInnerPIDLiftSyndrome m t x' =
          pidSyndromeOfIdx (profileLen m) t (mpSysPIDSyndromeIdx m t x)
      else
        mpInnerPIDDirectSyndrome m t x' =
          mpSysPIDDirectSyndromeOfIdx m t (mpSysPIDSyndromeIdx m t x))
  have hx_mem : x ∈ Lx := List.mem_map.mpr
    ⟨multiPermLexRankEquiv m x, List.mem_finRange _,
      (multiPermLexRankEquiv m).symm_apply_apply x⟩
  have hxP : P x = true := by
    simp only [P, decide_eq_true_eq, hy', true_and]
    exact (mpSysPID_syndrome_match_iff (by omega) t x x).mpr rfl
  obtain ⟨x', hx'find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨x, hx_mem, hxP⟩)
  have hx'P : P x' = true := List.find?_some hx'find
  dsimp only [P] at hx'P
  have hx'prop := decide_eq_true_eq.mp hx'P
  have hsyn : mpSysPIDSyndromeIdx m t x' = mpSysPIDSyndromeIdx m t x :=
    (mpSysPID_syndrome_match_iff (by omega) t x' x).mp hx'prop.2
  have hx'_eq : x' = x := by
    by_contra hne
    obtain ⟨v, hvx', hvx⟩ := mp_common_data_pid_le hx'prop.1 hy'
    exact Finset.disjoint_left.mp
      (mpSysPIDSyndromeIdx_fiber_corrects hm ht htn (mpSysPIDSyndromeIdx m t x)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsyn⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hne) hvx' hvx
  rw [mpSysPIDDec_def]
  dsimp only
  rw [hlook]
  dsimp only
  rw [hrank]
  simp only [hj_lt, ↓reduceIte]
  exact hx'find.trans (congrArg some hx'_eq)

/-- Error-correction property `IsMPPIDCode` for `mpSysPIDCode` (`mp:thm:main` (ii)). -/
theorem mpSysPIDCode_isMPPIDCode {k : ℕ} {m : Fin k → ℕ} (hm : ∀ a : Fin k, 1 ≤ m a) {t : ℕ}
    (ht : 1 ≤ t) (hn : mpSysThreshold t ≤ profileLen m) :
    IsMPPIDCode (augmentProfile m (mpSysPIDMarkers m t)) t (mpSysPIDCode m t) := by
  intro c₁ hc₁ c₂ hc₂ hne
  rw [mpSysPIDCode_def] at hc₁ hc₂
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hc₁
  obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hc₂
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  have heq := Option.some.inj
    ((mpSysPIDDec_eq_some hm ht hn x₁ hy₁).symm.trans (mpSysPIDDec_eq_some hm ht hn x₂ hy₂))
  exact hne (congrArg (mpSysPIDEnc m t) heq)

private lemma mpCodeRedundancy_bound_of_markers_le {k r R : ℕ} {m : Fin k → ℕ}
    {enc : MultiPerm m → MultiPerm (augmentProfile m r)} (hinj : Function.Injective enc)
    (hn : 1 ≤ profileLen m) (hr : r ≤ R) :
    |mpCodeRedundancy (augmentProfile m r) (Finset.univ.image enc) -
      (r : ℝ) * Real.logb 2 (profileLen m : ℝ)| ≤
        ∑ j ∈ Finset.range R, Real.logb 2 ((j + 2 : ℕ) : ℝ) := by
  rw [mpCodeRedundancy_image_eq_encoderRedundancy hinj]
  obtain ⟨hlo, hhi⟩ := encoderRedundancy_bounds (n := profileLen m) (r := r) hn
  have hsub : ∑ j ∈ Finset.range r, Real.logb 2 ((j + 2 : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range R, Real.logb 2 ((j + 2 : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) fun j _ _ ↦
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ j + 2))
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range R, Real.logb 2 ((j + 2 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun j _ ↦
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ j + 2))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Systematic Multipermutation Codes** (`mp:thm:main`, `eq:red_mp`):
for every $t \ge 1$, there exist $N_0(t)$ and $C(t)$ depending only on $t$ such that for every
positive composition profile $\boldsymbol m$ of length $n \ge N_0(t)$:
(i) `mpSysSIDEnc m t` is full-systematic, `mpSysSIDCode m t` corrects up to $t$ SIDs with exact
decoder `mpSysSIDDec m t`, and $|\mathrm{red} - 5t \log_2 n| \le C(t)$;
(ii) `mpSysPIDEnc m t` is full-systematic, `mpSysPIDCode m t` corrects up to $t$ PIDs with exact
decoder `mpSysPIDDec m t`, and $|\mathrm{red} - r_{\mathrm{PID}}(\boldsymbol m, t) \log_2 n| \le
C(t)$. -/
theorem mp_main_systematic {t : ℕ} (ht : 1 ≤ t) :
    ∃ (N₀ : ℕ) (C : ℝ),
      ∀ {k : ℕ} (m : Fin k → ℕ), (∀ a : Fin k, 1 ≤ m a) → N₀ ≤ profileLen m →
        (IsMPFullSystematic (mpSysSIDEnc m t) ∧
          IsMPSIDCode (augmentProfile m (5 * t)) t (mpSysSIDCode m t) ∧
          (∀ (x : MultiPerm m) (y : List (Fin (k + 5 * t))),
            y ∈ mpSIDDescendantsLe t (mpSysSIDEnc m t x).1 →
              mpSysSIDDec m t y = some x) ∧
          |mpCodeRedundancy (augmentProfile m (5 * t)) (mpSysSIDCode m t) -
            (5 * t : ℝ) * Real.logb 2 (profileLen m : ℝ)| ≤ C) ∧
        (IsMPFullSystematic (mpSysPIDEnc m t) ∧
          IsMPPIDCode (augmentProfile m (mpSysPIDMarkers m t)) t (mpSysPIDCode m t) ∧
          (∀ (x : MultiPerm m) (y : List ℕ),
            y ∈ mpPIDDescendantsLe t (mpSysPIDEnc m t x).1 →
              mpSysPIDDec m t y = some x) ∧
          |mpCodeRedundancy (augmentProfile m (mpSysPIDMarkers m t)) (mpSysPIDCode m t) -
            (mpSysPIDMarkers m t : ℝ) * Real.logb 2 (profileLen m : ℝ)| ≤ C) := by
  refine ⟨mpSysThreshold t,
    ∑ j ∈ Finset.range (7 * t - 1), Real.logb 2 ((j + 2 : ℕ) : ℝ),
    fun {k} m hm hn ↦ ?_⟩
  have htn : t < profileLen m := t_lt_of_mpSysThreshold hn
  have hsid_sys := isMPFullSystematic_mpSysSIDEnc m t
  have hsid_inj := (isMPFullSystematic_iff.mp hsid_sys).1
  have hpid_sys := isMPFullSystematic_mpSysPIDEnc m t
  have hpid_inj := (isMPFullSystematic_iff.mp hpid_sys).1
  have hsid_red :
      |mpCodeRedundancy (augmentProfile m (5 * t)) (mpSysSIDCode m t) -
        ((5 * t : ℕ) : ℝ) * Real.logb 2 (profileLen m : ℝ)| ≤
      ∑ j ∈ Finset.range (7 * t - 1), Real.logb 2 ((j + 2 : ℕ) : ℝ) := by
    rw [mpSysSIDCode_def]
    exact mpCodeRedundancy_bound_of_markers_le (R := 7 * t - 1) hsid_inj (by omega) (by omega)
  have hpid_red :
      |mpCodeRedundancy (augmentProfile m (mpSysPIDMarkers m t)) (mpSysPIDCode m t) -
        (mpSysPIDMarkers m t : ℝ) * Real.logb 2 (profileLen m : ℝ)| ≤
      ∑ j ∈ Finset.range (7 * t - 1), Real.logb 2 ((j + 2 : ℕ) : ℝ) := by
    rw [mpSysPIDCode_def]
    exact mpCodeRedundancy_bound_of_markers_le (R := 7 * t - 1) hpid_inj (by omega)
      (mpSysPIDMarkers_le m t)
  rw [show ((5 * t : ℕ) : ℝ) = (5 * t : ℝ) by push_cast; ring] at hsid_red
  exact ⟨⟨hsid_sys, mpSysSIDCode_isMPSIDCode m ht hn,
      fun x _ hy ↦ mpSysSIDDec_eq_some m ht hn x hy, hsid_red⟩,
    ⟨hpid_sys, mpSysPIDCode_isMPPIDCode hm ht hn,
      fun x _ hy ↦ mpSysPIDDec_eq_some hm ht hn x hy, hpid_red⟩⟩

/-- Concrete non-vacuity witness for `mp_main_systematic`: at $t = 2$ on a two-class profile
$\boldsymbol m = (\ell, \ell)$ with repeated multiplicities $\ell \ge 3$ and $2\ell \ge N_0$, all
hypotheses hold jointly, the message space and codebooks have size $> 1$, and the profile-adaptive
marker count strictly improves on $7t - 1 = 13$ via $r_{\mathrm{PID}}(\boldsymbol m, 2) = 10$. -/
theorem mp_main_systematic_nonvacuous :
    ∃ (m : Fin 2 → ℕ) (C : ℝ),
      (∀ a : Fin 2, 3 ≤ m a) ∧
      mpSysPIDMarkers m 2 = 10 ∧
      1 < (mpSysSIDCode m 2).card ∧
      1 < (mpSysPIDCode m 2).card ∧
      IsMPFullSystematic (mpSysSIDEnc m 2) ∧
      IsMPSIDCode (augmentProfile m 10) 2 (mpSysSIDCode m 2) ∧
      IsMPFullSystematic (mpSysPIDEnc m 2) ∧
      IsMPPIDCode (augmentProfile m (mpSysPIDMarkers m 2)) 2 (mpSysPIDCode m 2) ∧
      |mpCodeRedundancy (augmentProfile m (mpSysPIDMarkers m 2)) (mpSysPIDCode m 2) -
        10 * Real.logb 2 (profileLen m : ℝ)| ≤ C := by
  obtain ⟨N₀, C, hmain⟩ := mp_main_systematic (t := 2) (by decide)
  let ell := max 3 N₀
  let m : Fin 2 → ℕ := fun _ ↦ ell
  have hell3 : 3 ≤ ell := le_max_left 3 N₀
  have hm1 : ∀ a : Fin 2, 1 ≤ m a := fun _ ↦ by dsimp [m]; omega
  have hlen : profileLen m = 2 * ell := by
    change ∑ a : Fin 2, m a = 2 * ell
    simp [m, two_mul]
  have hN₀ : N₀ ≤ profileLen m := by
    have : N₀ ≤ ell := le_max_right 3 N₀
    omega
  obtain ⟨hsid, hpid⟩ := hmain m hm1 hN₀
  have hsing : hasSingletonClass m = 0 :=
    (hasSingletonClass_eq_zero_iff m).mpr fun _ ↦ by dsimp [m]; omega
  have hvan : maxVanishCard m 2 = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun A hA ↦ ?_)
    by_contra hne
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hle : ∑ b ∈ A, m b ≤ 2 := mem_vanishSets_iff.mp hA
    have hge : m a ≤ ∑ b ∈ A, m b := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha
    have hma : m a = ell := rfl
    rw [hma] at hge
    omega
  have hrm : mpSysPIDMarkers m 2 = 10 := by
    rw [mpSysPIDMarkers_def, hsing, hvan]; decide
  have hcard_gt : 1 < Fintype.card (MultiPerm m) := by
    have hprod : ∏ a : Fin 2, (m a).factorial = ell.factorial * ell.factorial := by
      rw [Fin.prod_univ_two]
    have hc : Fintype.card (MultiPerm m) * (ell.factorial * ell.factorial) =
        (2 * ell).factorial := by
      rw [← hprod, card_multiPerm m, hlen]
    by_contra hle1
    have hle : Fintype.card (MultiPerm m) ≤ 1 := by omega
    have hmul : (2 * ell).factorial ≤ 1 * (ell.factorial * ell.factorial) := by
      rw [← hc]; exact Nat.mul_le_mul_right _ hle
    have hlt : ell.factorial * ell.factorial < (2 * ell).factorial := by
      have hchoose : 2 ≤ (2 * ell).choose ell := by
        have h1 := Nat.choose_le_middle 1 (2 * ell)
        rw [Nat.choose_one_right, Nat.mul_div_right ell (by decide : 0 < 2)] at h1
        omega
      have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : ell ≤ 2 * ell)
      rw [show 2 * ell - ell = ell by omega] at hfac
      nlinarith [Nat.factorial_pos ell]
    omega
  have hsid_card : 1 < (mpSysSIDCode m 2).card := by
    rw [mpSysSIDCode_def,
      Finset.card_image_of_injective _ (isMPFullSystematic_iff.mp hsid.1).1, Finset.card_univ]
    exact hcard_gt
  have hpid_card : 1 < (mpSysPIDCode m 2).card := by
    rw [mpSysPIDCode_def,
      Finset.card_image_of_injective _ (isMPFullSystematic_iff.mp hpid.1).1, Finset.card_univ]
    exact hcard_gt
  refine ⟨m, C, fun _ ↦ hell3, hrm, hsid_card, hpid_card, hsid.1, hsid.2.1, hpid.1, hpid.2.1, ?_⟩
  have hred := hpid.2.2.2
  have hrmR : ((mpSysPIDMarkers m 2 : ℕ) : ℝ) = 10 := by exact_mod_cast hrm
  rw [hrmR] at hred
  exact hred

end Papers.arxiv_2609_37578
