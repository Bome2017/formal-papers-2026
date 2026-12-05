module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ailsa Robertson, Christian Schaffner,
   Sebastian R. Verschoor, "Integrity from Algebraic Manipulation Detection in Trusted-Repeater
   QKD Networks", arXiv:2602.00069, https://arxiv.org/abs/2602.00069. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
public import CslibFrontier.Languages.Probabilistic.Sum
public import Papers.arxiv_2602_00069.AMD
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Secret Sharing, Shift-Robustness, and Security Games (`Ind-SSS`, `Shift-Robust-SSS`)

Formalization of Section 2.1, Construction 2 (`constr:robust-share`), Section 3.1
(`defn:shift-robust` and `lem:shift-sss`), and the secret-sharing games of Appendix B
(`alg:ind-sss` and `fig:shiftsss`) of Robertson, Schaffner, and Verschoor, *Integrity from
Algebraic Manipulation Detection in Trusted-Repeater QKD Networks* (`arXiv:2602.00069`).

## Main definitions

* `Papers.arxiv_2602_00069.optAdd`, `Papers.arxiv_2602_00069.optSub`,
  `Papers.arxiv_2602_00069.optVecAdd`: arithmetic with missing value `⊥` (`none`) where
  `⊥ + x = x + ⊥ = ⊥` (`main.tex:429-430`).
* `Papers.arxiv_2602_00069.SecretSharingScheme`: secret-sharing scheme over an upstream
  `Cslib.Crypto.Protocols.SecretSharing.AccessStructure (Fin n)` (`main.tex:440-463`).
* `Papers.arxiv_2602_00069.additiveSSS`: `(m + 1)`-out-of-`(m + 1)` additive secret sharing
  built on `Cslib.Crypto.Protocols.SecretSharing.additiveShare` (`main.tex:467-480`).
* `Papers.arxiv_2602_00069.robustSSS`: Construction 2 (`constr:robust-share`,
  `main.tex:589-595`), composing a secret-sharing scheme with an AMD code.
* `Papers.arxiv_2602_00069.pmfSpec`, `Papers.arxiv_2602_00069.ClassicalOracleAdv`:
  computationally unbounded adaptive probabilistic oracle programs built on `Cslib.OracleComp`.
* `Papers.arxiv_2602_00069.indSSSGame`, `Papers.arxiv_2602_00069.shiftRobustSSSGame`:
  the formal `Ind-SSS` (`alg:ind-sss`) and `Shift-Robust-SSS` (`fig:shiftsss`) games as
  `Cslib.Crypto.Game` values.

## Main results

* `Papers.arxiv_2602_00069.additiveSSS_isPerfectlyConfidential`,
  `Papers.arxiv_2602_00069.additiveSSS_isLinear`: additive secret sharing is perfectly
  confidential and linear.
* `Papers.arxiv_2602_00069.robustSSS_isPerfectlyConfidential`: Construction 2 preserves perfect
  confidentiality.
* `Papers.arxiv_2602_00069.indSSS_succProbability_eq_half_of_unqualified` and
  `Papers.arxiv_2602_00069.indSSS_succProbability_le_half`: sharp characterization of `Ind-SSS`
  for unqualified and arbitrary adversaries (`eq:ind-sss`).
* `Papers.arxiv_2602_00069.indSSS_counterexample_qualified`: counterexample showing that an
  unrestricted adversary corrupting a qualified set forces `Pr[Ind-SSS = 1] = 0 ≠ 1/2`.
* `Papers.arxiv_2602_00069.lem_shift_sss`: Lemma 2 (`lem:shift-sss`, `main.tex:981-1009`) for
  the full adaptive `Shift-Robust-SSS` game (`fig:shiftsss`), with static corollary
  `Papers.arxiv_2602_00069.lem_shift_sss_static` (`defn:shift-robust`).
-/

public section

namespace Papers.arxiv_2602_00069

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal NNReal

/-! ### Arithmetic with missing value `⊥` (`none`) -/

section OptionArith

variable {G : Type*}

/-- Addition on `G ∪ {⊥}` (`Option G`) with `⊥ + x = x + ⊥ = ⊥` (`main.tex:429-430`). -/
@[expose] def optAdd [Add G] : Option G → Option G → Option G
  | some a, some b => some (a + b)
  | _, _ => none

/-- Subtraction on `G ∪ {⊥}` (`Option G`) with `⊥ - x = x - ⊥ = ⊥`. -/
@[expose] def optSub [Sub G] : Option G → Option G → Option G
  | some a, some b => some (a - b)
  | _, _ => none

@[simp] theorem optAdd_some_some [Add G] (a b : G) : optAdd (some a) (some b) = some (a + b) := rfl
@[simp] theorem optAdd_none_left [Add G] (x : Option G) : optAdd none x = none := rfl
@[simp] theorem optAdd_none_right [Add G] (x : Option G) : optAdd x none = none := by
  cases x <;> rfl

@[simp] theorem optSub_some_some [Sub G] (a b : G) : optSub (some a) (some b) = some (a - b) := rfl
@[simp] theorem optSub_none_left [Sub G] (x : Option G) : optSub none x = none := rfl
@[simp] theorem optSub_none_right [Sub G] (x : Option G) : optSub x none = none := by
  cases x <;> rfl

/-- Element-wise addition of share vectors in `(G ∪ {⊥})^n` (`main.tex:475-476`). -/
@[expose] def optVecAdd [Add G] {n : ℕ} (u v : Fin n → Option G) : Fin n → Option G :=
  fun i ↦ optAdd (u i) (v i)

/-- The set of indices where a partial share vector `v : Fin n → Option Y` is non-missing. -/
@[expose] def optSupport {n : ℕ} {Y : Type*} (v : Fin n → Option Y) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (v i).isSome

@[simp] theorem mem_optSupport {n : ℕ} {Y : Type*} (v : Fin n → Option Y) (i : Fin n) :
    i ∈ optSupport v ↔ (v i).isSome := by
  simp only [optSupport, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Restricting a full share vector `vec` to the non-missing support of `v` gives a vector with
the same support as `v`. -/
theorem optSupport_restrict {n : ℕ} {Y : Type*} (vec : Fin n → Y) (v : Fin n → Option Y) :
    optSupport (fun i ↦ if i ∈ optSupport v then some (vec i) else none) = optSupport v := by
  ext i
  simp only [mem_optSupport]
  by_cases hi : (v i).isSome <;> simp [hi]

theorem optVecAdd_some_eq_restrict [Add G] {n : ℕ} (vec : Fin n → G) (v : Fin n → Option G) :
    optVecAdd (fun i ↦ some (vec i)) v =
      optVecAdd (fun i ↦ if i ∈ optSupport v then some (vec i) else none) v := by
  funext i
  cases hv : v i with
  | none => simp [optVecAdd, optSupport, hv]
  | some x => simp [optVecAdd, optSupport, hv]

theorem optSupport_optVecAdd_some [Add G] {n : ℕ} (vec : Fin n → G) (v : Fin n → Option G) :
    optSupport (optVecAdd (fun i ↦ some (vec i)) v) = optSupport v := by
  ext i
  cases hv : v i <;> simp [optVecAdd, hv]

end OptionArith

/-! ### Secret-Sharing Schemes, Additive Sharing, and Construction 2 -/

/-- A secret-sharing scheme `(Share, Recover)` over `n` parties (`main.tex:440-463`), using the
upstream monotone `AccessStructure (Fin n)` from `CslibFrontier`. -/
@[ext]
structure SecretSharingScheme (n : ℕ) (S Y : Type*) where
  /-- Monotone access structure determining qualified subsets of parties. -/
  access : AccessStructure (Fin n)
  /-- Probabilistic sharing algorithm `Share : S → PMF (Fin n → Y)`. -/
  share : S → PMF (Fin n → Y)
  /-- Deterministic recovery algorithm `Recover : (Y ∪ {⊥})^n → S ∪ {⊥}`. -/
  recover : (Fin n → Option Y) → Option S
  /-- Correctness: every qualified subset `B` recovers `s` from every supported sharing of `s`. -/
  correct : ∀ (B : Finset (Fin n)), access.authorized B → ∀ (s : S),
    ∀ vec ∈ (share s).support,
      recover (fun i ↦ if i ∈ B then some (vec i) else none) = some s

namespace SecretSharingScheme

variable {n : ℕ} {S Y G : Type*}

/-- Marginal share distribution seen by coalition `A ⊆ Fin n` on secret `s`. -/
noncomputable def viewDist (sss : SecretSharingScheme n S Y) (A : Finset (Fin n)) (s : S) :
    PMF ((i : A) → Y) :=
  (sss.share s).map fun vec i ↦ vec i.1

/-- Perfect confidentiality (`main.tex:460-463`): for every unqualified subset `A`, the marginal
distribution of `{S_i}_{i ∈ A}` is independent of the secret `s`. -/
@[expose] def IsPerfectlyConfidential (sss : SecretSharingScheme n S Y) : Prop :=
  ∀ (A : Finset (Fin n)), ¬ sss.access.authorized A →
    ∀ s₀ s₁ : S, sss.viewDist A s₀ = sss.viewDist A s₁

/-- Linearity of a secret-sharing scheme over an additive commutative group `G`
(`main.tex:473-478`, including Footnote 1): recovery returns `⊥` (`none`) on any unqualified
support, and is additive on vectors sharing a qualified support. -/
structure IsLinear [AddCommGroup G] (sss : SecretSharingScheme n G G) : Prop where
  /-- Recovery rejects (`none`) whenever the set of non-missing shares is unqualified. -/
  recover_none_of_not_authorized :
    ∀ v : Fin n → Option G, ¬ sss.access.authorized (optSupport v) → sss.recover v = none
  /-- Additivity of `recover` on vectors with the same qualified non-missing support. -/
  recover_optVecAdd :
    ∀ u v : Fin n → Option G, optSupport u = optSupport v →
      sss.access.authorized (optSupport v) →
      sss.recover (optVecAdd u v) = optAdd (sss.recover u) (sss.recover v)

/-- Adding an arbitrary shift vector `Δ : Fin n → Option G` to a valid sharing `vec` of `c`
recovers `some c + recover Δ` when `optSupport Δ` is qualified, and `none` otherwise. -/
theorem IsLinear.recover_add_share [AddCommGroup G] {sss : SecretSharingScheme n G G}
    (hlin : sss.IsLinear) {c : G} {vec : Fin n → G} (hvec : vec ∈ (sss.share c).support)
    (Δ : Fin n → Option G) :
    sss.recover (optVecAdd (fun i ↦ some (vec i)) Δ) = optAdd (some c) (sss.recover Δ) := by
  by_cases hauth : sss.access.authorized (optSupport Δ)
  · rw [optVecAdd_some_eq_restrict]
    rw [hlin.recover_optVecAdd _ Δ (optSupport_restrict vec Δ) hauth]
    rw [sss.correct (optSupport Δ) hauth c vec hvec]
  · have hnone1 : sss.recover (optVecAdd (fun i ↦ some (vec i)) Δ) = none :=
      hlin.recover_none_of_not_authorized _ (by rwa [optSupport_optVecAdd_some])
    have hnone2 : sss.recover Δ = none := hlin.recover_none_of_not_authorized Δ hauth
    rw [hnone1, hnone2, optAdd_none_right]

end SecretSharingScheme

/-- `(m + 1)`-out-of-`(m + 1)` additive secret sharing over a finite additive commutative group `G`
(`main.tex:467-480`), reusing `Cslib.Crypto.Protocols.SecretSharing.additiveAccessStructure` and
`additiveShare` from `CslibFrontier`. -/
noncomputable def additiveSSS (m : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    SecretSharingScheme (m + 1) G G where
  access := additiveAccessStructure m
  share s := (Cslib.Probability.PMF.uniformOfFintype (Fin m → G)).map fun r ↦ additiveShare r s
  recover v :=
    if h : ∀ i : Fin (m + 1), (v i).isSome then
      some (∑ i : Fin (m + 1), (v i).get (h i))
    else
      none
  correct B hB s vec hvec := by
    have huniv : B = Finset.univ := (additiveAccessStructure_authorized_iff m B).mp hB
    subst huniv
    simp only [PMF.mem_support_map_iff] at hvec
    obtain ⟨r, _, rfl⟩ := hvec
    have hall : ∀ i : Fin (m + 1), (if i ∈ (Finset.univ : Finset (Fin (m + 1)))
        then some (additiveShare r s i) else none).isSome := fun _ ↦ by simp
    simp only [Finset.mem_univ, ↓reduceIte, Option.isSome_some, forall_const, ↓reduceDIte,
      Option.get_some, additiveShare, Cslib.ProbComp.sum_completeShares]

/-- Additive secret sharing is perfectly confidential (`main.tex:467-479`), derived directly from
`Cslib.Crypto.Protocols.SecretSharing.additiveUniform_viewDist_eq`. -/
theorem additiveSSS_isPerfectlyConfidential (m : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    (additiveSSS m G).IsPerfectlyConfidential := by
  intro A hA s₀ s₁
  have h0 := additiveUniform_viewDist_eq m G hA s₀
  have h1 := additiveUniform_viewDist_eq m G hA s₁
  change ((Cslib.Probability.PMF.uniformOfFintype (Fin m → G)).map _).map _ =
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m → G)).map _).map _
  rw [PMF.map_comp, PMF.map_comp]
  exact h0.trans h1.symm

/-- Access structure of `(m + 1)`-out-of-`(m + 1)` additive secret sharing is
`additiveAccessStructure m`. -/
theorem additiveSSS_access (m : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    (additiveSSS m G).access = additiveAccessStructure m := by rfl

/-- Additive secret sharing is linear (`main.tex:473-478`). -/
theorem additiveSSS_isLinear (m : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    (additiveSSS m G).IsLinear where
  recover_none_of_not_authorized v hv := by
    have hnotall : ¬ ∀ i : Fin (m + 1), (v i).isSome := by
      intro hall
      apply hv
      dsimp only [additiveSSS]
      rw [additiveAccessStructure_authorized_iff]
      ext i
      simp [hall i]
    simp [additiveSSS, hnotall]
  recover_optVecAdd u v huv hauth := by
    have hvuniv : optSupport v = Finset.univ :=
      (additiveAccessStructure_authorized_iff m _).mp hauth
    have huuniv : optSupport u = Finset.univ := huv.trans hvuniv
    have hu : ∀ i : Fin (m + 1), (u i).isSome := fun i ↦ by
      have : i ∈ optSupport u := by rw [huuniv]; exact Finset.mem_univ i
      exact (mem_optSupport u i).mp this
    have hv : ∀ i : Fin (m + 1), (v i).isSome := fun i ↦ by
      have : i ∈ optSupport v := by rw [hvuniv]; exact Finset.mem_univ i
      exact (mem_optSupport v i).mp this
    have huvs : ∀ i : Fin (m + 1), (optVecAdd u v i).isSome := fun i ↦ by
      cases h1 : u i with
      | none => exact absurd (h1 ▸ hu i) (by simp)
      | some a =>
        cases h2 : v i with
        | none => exact absurd (h2 ▸ hv i) (by simp)
        | some b => simp [optVecAdd, h1, h2]
    simp only [additiveSSS, huvs, hu, hv, forall_const, ↓reduceDIte, optAdd_some_some]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hu i)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hv i)
    simp [optVecAdd, ha, hb]

/-- **Construction 2** (`constr:robust-share`, `main.tex:589-595`): composing a secret-sharing
scheme `(Share, Recover)` with an AMD code `(Encode, Decode)` via `Share*(s) = Share(Encode(s))`
and `Recover*(v) = Decode(Recover(v))`. -/
noncomputable def robustSSS {n : ℕ} {S G Y : Type*}
    (sss : SecretSharingScheme n G Y) (amd : AMDCode S G) : SecretSharingScheme n S Y where
  access := sss.access
  share s := (amd.encode s).bind sss.share
  recover v := (sss.recover v).bind amd.decode
  correct B hB s vec hvec := by
    rw [PMF.mem_support_bind_iff] at hvec
    obtain ⟨c, hc, hvec'⟩ := hvec
    rw [sss.correct B hB c vec hvec', Option.bind_some, amd.correct s c hc]

/-- Access structure of Construction 2 equals the underlying secret-sharing access structure. -/
theorem robustSSS_access {n : ℕ} {S G Y : Type*}
    (sss : SecretSharingScheme n G Y) (amd : AMDCode S G) :
    (robustSSS sss amd).access = sss.access := by rfl

/-- Construction 2 preserves perfect confidentiality. -/
theorem robustSSS_isPerfectlyConfidential {n : ℕ} {S G Y : Type*}
    {sss : SecretSharingScheme n G Y} (hconf : sss.IsPerfectlyConfidential)
    (amd : AMDCode S G) :
    (robustSSS sss amd).IsPerfectlyConfidential := by
  intro A hA s₀ s₁
  simp only [SecretSharingScheme.viewDist, robustSSS, PMF.map_bind]
  by_cases hG : Nonempty G
  · obtain ⟨c₀⟩ := hG
    have hconst (s : S) :
        (amd.encode s).bind (fun c ↦ (sss.share c).map (fun vec (i : A) ↦ vec i.1)) =
          sss.viewDist A c₀ := by
      have hfn : (fun c ↦ (sss.share c).map (fun vec (i : A) ↦ vec i.1)) =
          fun _ ↦ sss.viewDist A c₀ := funext fun c ↦ hconf A hA c c₀
      rw [hfn, PMF.bind_const]
    rw [hconst s₀, hconst s₁]
  · exfalso
    obtain ⟨c, _⟩ := (amd.encode s₀).support_nonempty
    exact hG ⟨c⟩

/-! ### Adaptive Oracle Programs & Secret-Sharing Games (`Ind-SSS`, `Shift-Robust-SSS`) -/

/-- Finite probabilistic sampling interface for computationally unbounded classical adversaries:
query `⟨m, p⟩` draws a fresh sample from `p : PMF (Fin m)`. -/
abbrev pmfSpec : OracleSpec.{0, 0} (Σ m : ℕ, PMF (Fin m)) :=
  fun ⟨m, _⟩ ↦ Fin m

/-- Standard PMF handler for `pmfSpec`. -/
@[expose] def pmfHandler (q : Σ m : ℕ, PMF (Fin m)) : PMF (pmfSpec q) :=
  q.2

/-- Evaluation of `pmfHandler` on a finite distribution query. -/
theorem pmfHandler_apply (q : Σ m : ℕ, PMF (Fin m)) : pmfHandler q = q.2 := by
  rfl

/-- A computationally unbounded classical adaptive adversary making arbitrary finite `PMF` draws
and typed external oracle calls in `spec`, built directly on `Cslib.OracleComp`. -/
abbrev ClassicalOracleAdv {Q : Type} (spec : OracleSpec.{0, 0} Q) (α : Type) :=
  OracleComp (pmfSpec ⊕ₒ spec) α

/-- The `SSS.Corrupt` oracle specification (`alg:ind-sss`, `fig:shiftsss`): querying party
`i : Fin n` returns its share `S_i : Y`. -/
abbrev corruptSSSpec (n : ℕ) (Y : Type) : OracleSpec.{0, 0} (Fin n) :=
  fun _ ↦ Y

/-- Private game state for `SSS.Corrupt`: the set `T` of corrupted parties and the shares
observed by the adversary. -/
@[ext]
structure CorruptState (n : ℕ) (Y : Type) where
  /-- Set `T ⊆ Fin n` of corrupted parties. -/
  corrupted : Finset (Fin n)
  /-- Shares revealed to the adversary (`some (S i)` for `i ∈ T`, `none` for `i ∉ T`). -/
  observed : Fin n → Option Y

/-- Initial empty corruption state (`T = ∅`). -/
@[expose] def CorruptState.empty (n : ℕ) (Y : Type) : CorruptState n Y :=
  ⟨∅, fun _ ↦ none⟩

/-- Stateful handler for `SSS.Corrupt(i)` (`alg:ind-sss:1350-1354`, `fig:shiftsss:1557-1560`). -/
noncomputable def corruptSSSOracle {n : ℕ} {Y : Type} (vec : Fin n → Y) (i : Fin n) :
    StateT (CorruptState n Y) PMF Y :=
  fun st ↦ PMF.pure (vec i, ⟨insert i st.corrupted, Function.update st.observed i (some (vec i))⟩)

/-- Evaluation of `corruptSSSOracle` on a state `st`. -/
theorem corruptSSSOracle_apply {n : ℕ} {Y : Type} (vec : Fin n → Y) (i : Fin n)
    (st : CorruptState n Y) :
    corruptSSSOracle vec i st =
      PMF.pure (vec i, ⟨insert i st.corrupted, Function.update st.observed i (some (vec i))⟩) := by
  rfl

/-- Execute a `ClassicalOracleAdv` against `SSS.Corrupt` on share vector `vec` starting from
corruption state `st₀`. -/
noncomputable def runCorruptSSS {n : ℕ} {Y α : Type} (vec : Fin n → Y)
    (prog : ClassicalOracleAdv (corruptSSSpec n Y) α) (st₀ : CorruptState n Y) :
    PMF (α × CorruptState n Y) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun q ↦ StateT.lift (pmfHandler q)) (corruptSSSOracle vec))
    prog).run st₀

/-- Unfolding `runCorruptSSS` as stateful `OracleComp.interpret` for compositional simulation
reductions. -/
theorem runCorruptSSS_eq_interpret {n : ℕ} {Y α : Type} (vec : Fin n → Y)
    (prog : ClassicalOracleAdv (corruptSSSpec n Y) α) (st₀ : CorruptState n Y) :
    runCorruptSSS vec prog st₀ =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun q ↦ StateT.lift (pmfHandler q)) (corruptSSSOracle vec))
        prog).run st₀ := by rfl

/-- Consistency of a corruption state with share vector `vec`: `observed i = some (vec i)` for
every `i ∈ corrupted`, and `none` outside `corrupted`. -/
private def CorruptState.Consistent {n : ℕ} {Y : Type} (vec : Fin n → Y)
    (st : CorruptState n Y) : Prop :=
  ∀ i : Fin n, (i ∈ st.corrupted → st.observed i = some (vec i)) ∧
    (i ∉ st.corrupted → st.observed i = none)

private theorem CorruptState.consistent_empty {n : ℕ} {Y : Type} (vec : Fin n → Y) :
    (CorruptState.empty n Y).Consistent vec := fun _ ↦
  ⟨fun h ↦ absurd h (Finset.notMem_empty _), fun _ ↦ rfl⟩

private theorem CorruptState.consistent_insert {n : ℕ} {Y : Type} {vec : Fin n → Y}
    {st : CorruptState n Y} (h : st.Consistent vec) (i : Fin n) :
    (⟨insert i st.corrupted, Function.update st.observed i (some (vec i))⟩ :
      CorruptState n Y).Consistent vec := by
  intro j
  by_cases hji : j = i
  · subst hji
    simp [Function.update_self]
  · refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · dsimp only at hj ⊢
      rw [Function.update_of_ne hji]
      exact (h j).1 (by simpa [Finset.mem_insert, hji] using hj)
    · dsimp only at hj ⊢
      rw [Function.update_of_ne hji]
      exact (h j).2 fun hm ↦ hj (Finset.mem_insert_of_mem hm)

private theorem runCorruptSSS_corrupted_subset {n : ℕ} {Y α : Type} (vec : Fin n → Y)
    (prog : ClassicalOracleAdv (corruptSSSpec n Y) α) (st₀ : CorruptState n Y)
    {a : α} {st : CorruptState n Y}
    (hmem : (a, st) ∈ (runCorruptSSS vec prog st₀).support) :
    st₀.corrupted ⊆ st.corrupted := by
  unfold runCorruptSSS at hmem
  exact OracleComp.run_interpret_invariant
    (OracleComp.sumHandler (fun q ↦ StateT.lift (pmfHandler q)) (corruptSSSOracle vec))
    (fun s ↦ st₀.corrupted ⊆ s.corrupted)
    (fun q s hs a' s' hstep ↦ by
      cases q with
      | inl q' =>
        simp only [StateT.lift, pmfHandler,
          Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
        obtain ⟨_, _, _, rfl⟩ := hstep
        exact hs
      | inr i =>
        simp only [corruptSSSOracle, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hstep
        rw [hstep.2]
        exact hs.trans (Finset.subset_insert i s.corrupted))
    prog st₀ Finset.Subset.rfl a st hmem

private theorem runCorruptSSS_consistent {n : ℕ} {Y α : Type} (vec : Fin n → Y)
    (prog : ClassicalOracleAdv (corruptSSSpec n Y) α) {st₀ : CorruptState n Y}
    (hst₀ : st₀.Consistent vec) {a : α} {st : CorruptState n Y}
    (hmem : (a, st) ∈ (runCorruptSSS vec prog st₀).support) :
    st.Consistent vec := by
  unfold runCorruptSSS at hmem
  exact OracleComp.run_interpret_invariant
    (OracleComp.sumHandler (fun q ↦ StateT.lift (pmfHandler q)) (corruptSSSOracle vec))
    (CorruptState.Consistent vec)
    (fun q s hs a' s' hstep ↦ by
      cases q with
      | inl q' =>
        simp only [StateT.lift, pmfHandler,
          Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
        obtain ⟨_, _, _, rfl⟩ := hstep
        exact hs
      | inr i =>
        simp only [corruptSSSOracle, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hstep
        rw [hstep.2]
        exact CorruptState.consistent_insert hs i)
    prog st₀ hst₀ a st hmem

/-- Purely adversary-dependent execution weight for a target outcome `(a, st)` starting from `st₀`,
completely independent of the underlying share vector `vec`. -/
private noncomputable def corruptAdvWeight {n : ℕ} {Y α : Type}
    (prog : ClassicalOracleAdv (corruptSSSpec n Y) α)
    (st₀ : CorruptState n Y) (res : α × CorruptState n Y) : ℝ≥0∞ :=
  match prog with
  | .pure a => @ite _ (res = (a, st₀)) (Classical.propDecidable _) 1 0
  | .liftBind (.inl ⟨_, p⟩) k => ∑ y, p y * corruptAdvWeight (k y) st₀ res
  | .liftBind (.inr i) k =>
    match res.2.observed i with
    | none => 0
    | some v =>
      if i ∈ res.2.corrupted then
        corruptAdvWeight (k v)
          ⟨insert i st₀.corrupted, Function.update st₀.observed i (some v)⟩ res
      else 0

/-- **Trace factorization lemma**: the probability of reaching `(a, st)` under share vector `vec`
factors into the indicator of `st.Consistent vec` times the share-independent weight
`corruptAdvWeight`. -/
private theorem runCorruptSSS_apply_eq {n : ℕ} {Y α : Type} (vec : Fin n → Y)
    (prog : ClassicalOracleAdv (corruptSSSpec n Y) α) (st₀ : CorruptState n Y)
    (hst₀ : st₀.Consistent vec) (res : α × CorruptState n Y) :
    runCorruptSSS vec prog st₀ res =
      @ite _ (res.2.Consistent vec) (Classical.propDecidable _)
        (corruptAdvWeight prog st₀ res) 0 := by
  classical
  induction prog generalizing st₀ with
  | pure a =>
    change (PMF.pure (a, st₀)) res = _
    simp only [PMF.pure_apply, corruptAdvWeight]
    by_cases heq : res = (a, st₀)
    · subst heq
      simp only [↓reduceIte, hst₀]
    · simp only [heq, ↓reduceIte, ite_self]
  | liftBind q k ih =>
    cases q with
    | inl q' =>
      rcases q' with ⟨m, p⟩
      have hstep : runCorruptSSS vec (.liftBind (Sum.inl ⟨m, p⟩) k) st₀ =
          p.bind fun y ↦ runCorruptSSS vec (k y) st₀ := by
        unfold runCorruptSSS
        have hq : (.liftBind (Sum.inl ⟨m, p⟩) k :
            ClassicalOracleAdv (corruptSSSpec n Y) α) =
            OracleComp.query (Sum.inl ⟨m, p⟩) >>= k := rfl
        rw [hq, OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
        simp only [StateT.lift, pmfHandler,
          Cslib.Probability.PMF.monad_bind_eq_bind, Cslib.Probability.PMF.monad_pure_eq_pure,
          PMF.bind_bind, PMF.pure_bind]
      rw [hstep, PMF.bind_apply, tsum_fintype]
      simp only [corruptAdvWeight]
      by_cases hcon : res.2.Consistent vec
      · simp only [hcon, ↓reduceIte]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [ih y st₀ hst₀, ite_eq_left_iff.mpr fun h ↦ absurd hcon h]
      · simp only [hcon, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [ih y st₀ hst₀, ite_eq_right_iff.mpr fun h ↦ absurd h hcon, mul_zero]
    | inr i =>
      let st₁ : CorruptState n Y :=
        ⟨insert i st₀.corrupted, Function.update st₀.observed i (some (vec i))⟩
      have hstep : runCorruptSSS vec (.liftBind (Sum.inr i) k) st₀ =
          runCorruptSSS vec (k (vec i)) st₁ := by
        unfold runCorruptSSS
        have hq : (.liftBind (Sum.inr i) k :
            ClassicalOracleAdv (corruptSSSpec n Y) α) =
            OracleComp.query (Sum.inr i) >>= k := rfl
        rw [hq, OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
        simp only [corruptSSSOracle,
          Cslib.Probability.PMF.monad_bind_eq_bind, PMF.pure_bind]
        rfl
      rw [hstep, ih (vec i) st₁ (CorruptState.consistent_insert hst₀ i)]
      by_cases hcon : res.2.Consistent vec
      · simp only [hcon, ↓reduceIte, corruptAdvWeight]
        by_cases hi : i ∈ res.2.corrupted
        · have hobs : res.2.observed i = some (vec i) := (hcon i).1 hi
          simp only [hobs, hi, ↓reduceIte, st₁]
        · have hobs : res.2.observed i = none := (hcon i).2 hi
          simp only [hobs]
          by_contra hne
          have hmem : res ∈ (runCorruptSSS vec (k (vec i)) st₁).support := by
            rw [PMF.mem_support_iff, ih (vec i) st₁ (CorruptState.consistent_insert hst₀ i),
              ite_eq_left_iff.mpr fun h ↦ absurd hcon h]
            exact hne
          have hsub := runCorruptSSS_corrupted_subset vec (k (vec i)) st₁ hmem
          exact hi (hsub (Finset.mem_insert_self i st₀.corrupted))
      · simp only [hcon, ↓reduceIte]

/-- **Core adaptive confidentiality theorem**: under a perfectly confidential secret-sharing scheme,
the joint distribution of `(output, final corruption state)` restricted to any unqualified final
set `st.corrupted` is completely independent of the shared secret `c`. -/
theorem bind_runCorruptSSS_eq_of_not_authorized {n : ℕ} {S : Type*} {Y α : Type}
    {sss : SecretSharingScheme n S Y} (hconf : sss.IsPerfectlyConfidential)
    (prog : ClassicalOracleAdv (corruptSSSpec n Y) α)
    (s₀ s₁ : S) (res : α × CorruptState n Y)
    (hunqual : ¬ sss.access.authorized res.2.corrupted) :
    ((sss.share s₀).bind fun vec ↦ runCorruptSSS vec prog (CorruptState.empty n Y)) res =
      ((sss.share s₁).bind fun vec ↦ runCorruptSSS vec prog (CorruptState.empty n Y)) res := by
  classical
  have hmass (s : S) :
      ((sss.share s).bind fun vec ↦ runCorruptSSS vec prog (CorruptState.empty n Y)) res =
        corruptAdvWeight prog (CorruptState.empty n Y) res *
          (sss.share s).toOuterMeasure {vec | res.2.Consistent vec} := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun vec ↦ ?_
    rw [runCorruptSSS_apply_eq vec prog (CorruptState.empty n Y)
      (CorruptState.consistent_empty vec)]
    by_cases hcon : res.2.Consistent vec
    · simp only [hcon, ↓reduceIte, Set.indicator_of_mem, Set.mem_ofPred_eq, mul_comm]
    · have hnot : vec ∉ {vec | res.2.Consistent vec} := hcon
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcon, Set.indicator_of_notMem hnot, mul_zero,
        mul_zero]
  rw [hmass s₀, hmass s₁]
  congr 1
  by_cases hvalid :
      (∀ i ∈ res.2.corrupted, (res.2.observed i).isSome) ∧
      (∀ i ∉ res.2.corrupted, res.2.observed i = none)
  · let target : (i : res.2.corrupted) → Y := fun i ↦ (res.2.observed i.1).get (hvalid.1 i.1 i.2)
    have hset : {vec : Fin n → Y | res.2.Consistent vec} =
        (fun vec (i : res.2.corrupted) ↦ vec i.1) ⁻¹' {target} := by
      ext vec
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        CorruptState.Consistent]
      constructor
      · intro hcon
        funext ⟨i, hi⟩
        have h1 := (hcon i).1 hi
        have h2 := Option.some_get (hvalid.1 i hi)
        exact Option.some.inj (h1.symm.trans h2.symm)
      · intro heq i
        refine ⟨fun hi ↦ ?_, fun hni ↦ hvalid.2 i hni⟩
        have h1 := congrFun heq ⟨i, hi⟩
        simpa only [target, h1] using (Option.some_get (hvalid.1 i hi)).symm
    rw [hset, ← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply]
    change (sss.viewDist res.2.corrupted s₀).toOuterMeasure {target} =
      (sss.viewDist res.2.corrupted s₁).toOuterMeasure {target}
    rw [hconf res.2.corrupted hunqual s₀ s₁]
  · have hempty : {vec : Fin n → Y | res.2.Consistent vec} = ∅ := by
      ext vec
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hcon
      apply hvalid
      refine ⟨fun i hi ↦ ?_, fun i hni ↦ (hcon i).2 hni⟩
      rw [(hcon i).1 hi]
      exact rfl
    rw [hempty]
    simp

/-! ### Indistinguishability Game `Ind-SSS` (`alg:ind-sss`, `main.tex:1334-1356`) -/

/-- An adversary `A = (A₀, A₁)` against `Ind-SSS` (`alg:ind-sss`, `main.tex:1334-1356`):
`chooseSecrets` (`A₀`) outputs challenge secrets `(s₀, s₁)` and internal state `stA`;
`guess` (`A₁`) queries `SSS.Corrupt` and outputs a guess bit `b' : Bool`. -/
structure IndSSSAdv (n : ℕ) (S : Type*) (Y : Type) where
  /-- Internal state passed from `A₀` to `A₁`. -/
  StateA : Type
  /-- Stage `A₀`: outputs `(s₀, s₁, stA)`. -/
  chooseSecrets : PMF (S × S × StateA)
  /-- Stage `A₁`: adaptive `SSS.Corrupt` oracle adversary guessing the challenge bit `b'`. -/
  guess : StateA → ClassicalOracleAdv (corruptSSSpec n Y) Bool

/-- Classical Boolean winning predicate for `Ind-SSS` and `Ind-Relay`: `b = b'` and the
corrupted set `T` is unqualified (`alg:ind-sss:1348`, `alg:ind-relay:1378`). -/
noncomputable def indWinCond {n : ℕ} (access : AccessStructure (Fin n)) (b b' : Bool)
    (T : Finset (Fin n)) : Bool :=
  @decide (b = b' ∧ ¬ access.authorized T) (Classical.propDecidable _)

/-- Characterization of `indWinCond = true`. -/
theorem indWinCond_eq_true_iff {n : ℕ} (access : AccessStructure (Fin n)) (b b' : Bool)
    (T : Finset (Fin n)) :
    indWinCond access b b' T = true ↔ b = b' ∧ ¬ access.authorized T := by
  simp [indWinCond]

/-- Whenever `T` is authorized, `indWinCond` returns `false`. -/
theorem indWinCond_eq_false_of_authorized {n : ℕ} {access : AccessStructure (Fin n)}
    (b b' : Bool) {T : Finset (Fin n)} (h : access.authorized T) :
    indWinCond access b b' T = false := by
  simp [indWinCond, h]

/-- The `Ind-SSS` security game (`alg:ind-sss`, `main.tex:1334-1356`), returning `true` iff
`b = b'` and the corrupted set `T` is unqualified. -/
noncomputable def indSSSGame {n : ℕ} {S : Type*} {Y : Type}
    (sss : SecretSharingScheme n S Y) (adv : IndSSSAdv n S Y) : Game :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
    adv.chooseSecrets.bind fun ⟨s₀, s₁, stA⟩ ↦
      (sss.share (if b then s₁ else s₀)).bind fun vec ↦
        (runCorruptSSS vec (adv.guess stA) (CorruptState.empty n Y)).map fun ⟨b', st⟩ ↦
          indWinCond sss.access b b' st.corrupted

/-- Express `indSSSGame` directly as a nested `PMF.bind` over the challenge bit, secrets, shares,
and oracle execution. -/
theorem indSSSGame_eq_bind {n : ℕ} {S : Type*} {Y : Type}
    (sss : SecretSharingScheme n S Y) (adv : IndSSSAdv n S Y) :
    indSSSGame sss adv =
      (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
        adv.chooseSecrets.bind fun ⟨s₀, s₁, stA⟩ ↦
          (sss.share (if b then s₁ else s₀)).bind fun vec ↦
            (runCorruptSSS vec (adv.guess stA) (CorruptState.empty n Y)).map fun ⟨b', st⟩ ↦
              indWinCond sss.access b b' st.corrupted := by
  rfl

/-- Predicate asserting that an `Ind-SSS` adversary is **unqualified**: in every supported run,
the set `T` of corrupted shares remains unqualified. -/
@[expose] def IndSSSAdv.IsUnqualified {n : ℕ} {S : Type*} {Y : Type}
    (sss : SecretSharingScheme n S Y) (adv : IndSSSAdv n S Y) : Prop :=
  ∀ (s₀ s₁ : S) (stA : adv.StateA), (s₀, s₁, stA) ∈ adv.chooseSecrets.support →
    ∀ (b : Bool) (vec : Fin n → Y), vec ∈ (sss.share (if b then s₁ else s₀)).support →
      ∀ (b' : Bool) (st : CorruptState n Y),
        (b', st) ∈ (runCorruptSSS vec (adv.guess stA) (CorruptState.empty n Y)).support →
          ¬ sss.access.authorized st.corrupted

/-- Exact formula for `Ind-SSS` under a perfectly confidential scheme: for fixed `(s₀, s₁, stA)`,
the winning probability equals `(1 / 2) * Pr[T is unqualified | b = false]`. -/
private theorem indSSS_fixed_eq_half_unqual {n : ℕ} {S : Type*} {Y : Type}
    {sss : SecretSharingScheme n S Y} (hconf : sss.IsPerfectlyConfidential)
    (s₀ s₁ : S) (prog : ClassicalOracleAdv (corruptSSSpec n Y) Bool) :
    ((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
      (sss.share (if b then s₁ else s₀)).bind fun vec ↦
        (runCorruptSSS vec prog (CorruptState.empty n Y)).map fun ⟨b', st⟩ ↦
          indWinCond sss.access b b' st.corrupted) true =
    (2 : ℝ≥0∞)⁻¹ *
      ((sss.share s₀).bind fun vec ↦
        runCorruptSSS vec prog (CorruptState.empty n Y)).toOuterMeasure
          {res | ¬ sss.access.authorized res.2.corrupted} := by
  classical
  let D (s : S) : PMF (Bool × CorruptState n Y) :=
    (sss.share s).bind fun vec ↦ runCorruptSSS vec prog (CorruptState.empty n Y)
  have hD (b : Bool) :
      ((sss.share (if b then s₁ else s₀)).bind fun vec ↦
        (runCorruptSSS vec prog (CorruptState.empty n Y)).map fun ⟨b', st⟩ ↦
          indWinCond sss.access b b' st.corrupted) true =
      ∑' res : Bool × CorruptState n Y,
        if b = res.1 ∧ ¬ sss.access.authorized res.2.corrupted then D (if b then s₁ else s₀) res
        else 0 := by
    have hmap : ((sss.share (if b then s₁ else s₀)).bind fun vec ↦
        (runCorruptSSS vec prog (CorruptState.empty n Y)).map fun ⟨b', st⟩ ↦
          indWinCond sss.access b b' st.corrupted) =
        (D (if b then s₁ else s₀)).map fun ⟨b', st⟩ ↦
          indWinCond sss.access b b' st.corrupted := by
      simp only [D, PMF.map_bind]
    rw [hmap, PMF.map_apply]
    refine tsum_congr fun ⟨b', st⟩ ↦ ?_
    dsimp only
    by_cases h : b = b' ∧ ¬ sss.access.authorized st.corrupted
    · have htr : indWinCond sss.access b b' st.corrupted = true :=
        (indWinCond_eq_true_iff _ _ _ _).mpr h
      simp only [htr, ↓reduceIte]
      simp [h]
    · have hfl : indWinCond sss.access b b' st.corrupted ≠ true :=
        mt (indWinCond_eq_true_iff _ _ _ _).mp h
      simp [h, Ne.symm hfl]
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  rw [← mul_add]
  have htrue := hD true
  have hfalse := hD false
  simp only [↓reduceIte, Bool.false_eq_true] at htrue hfalse ⊢
  rw [htrue, hfalse, ← tsum_add, PMF.toOuterMeasure_apply]
  congr 1
  refine tsum_congr fun ⟨b', st⟩ ↦ ?_
  by_cases hunq : ¬ sss.access.authorized st.corrupted
  · have heq : D s₁ (b', st) = D s₀ (b', st) :=
      bind_runCorruptSSS_eq_of_not_authorized hconf prog s₁ s₀ (b', st) hunq
    cases b' <;> simp [hunq, heq, D, PMF.bind_apply]
  · simp [hunq]

/-- **One-sided `Ind-SSS` bound for all adversaries**: under a perfectly confidential secret-sharing
scheme, every adversary (even one that may corrupt a qualified set) has winning probability at most
`1 / 2` in `Ind-SSS`. -/
theorem indSSS_succProbability_le_half {n : ℕ} {S : Type*} {Y : Type}
    {sss : SecretSharingScheme n S Y} (hconf : sss.IsPerfectlyConfidential)
    (adv : IndSSSAdv n S Y) :
    ((indSSSGame sss adv).succProbability : ℝ) ≤ 1 / 2 := by
  classical
  have hcomm : indSSSGame sss adv =
      adv.chooseSecrets.bind fun ⟨s₀, s₁, stA⟩ ↦
        (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
          (sss.share (if b then s₁ else s₀)).bind fun vec ↦
            (runCorruptSSS vec (adv.guess stA) (CorruptState.empty n Y)).map fun ⟨b', st⟩ ↦
              indWinCond sss.access b b' st.corrupted :=
    PMF.bind_comm _ _ _
  have hle : (indSSSGame sss adv) true ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [hcomm, PMF.bind_apply]
    calc
      ∑' x : S × S × adv.StateA, adv.chooseSecrets x * _
          ≤ ∑' x : S × S × adv.StateA, adv.chooseSecrets x * (2 : ℝ≥0∞)⁻¹ := by
        refine tsum_le_tsum fun ⟨s₀, s₁, stA⟩ ↦ ?_
        gcongr
        rw [indSSS_fixed_eq_half_unqual hconf s₀ s₁ (adv.guess stA)]
        have hle1 : ((sss.share s₀).bind fun vec ↦
            runCorruptSSS vec (adv.guess stA) (CorruptState.empty n Y)).toOuterMeasure
              {res | ¬ sss.access.authorized res.2.corrupted} ≤ 1 := by
          calc
            _ ≤ ((sss.share s₀).bind fun vec ↦
                runCorruptSSS vec (adv.guess stA) (CorruptState.empty n Y)).toOuterMeasure
                  Set.univ := MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
            _ = 1 := by
              rw [PMF.toOuterMeasure_apply]
              simp only [Set.indicator_univ, PMF.tsum_coe]
        exact mul_le_of_le_one_right' hle1
      _ = (∑' x : S × S × adv.StateA, adv.chooseSecrets x) * (2 : ℝ≥0∞)⁻¹ :=
        ENNReal.tsum_mul_right
      _ = (2 : ℝ≥0∞)⁻¹ := by rw [adv.chooseSecrets.tsum_coe, one_mul]
  have hreal := ENNReal.toReal_mono (by simp) hle
  simpa [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using hreal

/-- **Perfect confidentiality in `Ind-SSS` (`eq:ind-sss`, `main.tex:1330`)**: under a perfectly
confidential secret-sharing scheme, every **unqualified** adversary wins `Ind-SSS` with probability
exactly `1 / 2`. -/
theorem indSSS_succProbability_eq_half_of_unqualified {n : ℕ} {S : Type*} {Y : Type}
    {sss : SecretSharingScheme n S Y} (hconf : sss.IsPerfectlyConfidential)
    (adv : IndSSSAdv n S Y) (hunqual : adv.IsUnqualified sss) :
    ((indSSSGame sss adv).succProbability : ℝ) = 1 / 2 := by
  classical
  have hcomm : indSSSGame sss adv =
      adv.chooseSecrets.bind fun ⟨s₀, s₁, stA⟩ ↦
        (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
          (sss.share (if b then s₁ else s₀)).bind fun vec ↦
            (runCorruptSSS vec (adv.guess stA) (CorruptState.empty n Y)).map fun ⟨b', st⟩ ↦
              indWinCond sss.access b b' st.corrupted :=
    PMF.bind_comm _ _ _
  have heq : (indSSSGame sss adv) true = (2 : ℝ≥0∞)⁻¹ := by
    rw [hcomm, PMF.bind_apply]
    have hterm : ∀ x : S × S × adv.StateA,
        adv.chooseSecrets x *
          ((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b ↦
            (sss.share (if b then x.2.1 else x.1)).bind fun vec ↦
              (runCorruptSSS vec (adv.guess x.2.2) (CorruptState.empty n Y)).map fun ⟨b', st⟩ ↦
                indWinCond sss.access b b' st.corrupted) true =
          adv.chooseSecrets x * (2 : ℝ≥0∞)⁻¹ := by
      rintro ⟨s₀, s₁, stA⟩
      by_cases hmem : (s₀, s₁, stA) ∈ adv.chooseSecrets.support
      · rw [indSSS_fixed_eq_half_unqual hconf s₀ s₁ (adv.guess stA)]
        have hone : ((sss.share s₀).bind fun vec ↦
            runCorruptSSS vec (adv.guess stA) (CorruptState.empty n Y)).toOuterMeasure
              {res | ¬ sss.access.authorized res.2.corrupted} = 1 := by
          rw [PMF.toOuterMeasure_apply_eq_one_iff]
          rintro ⟨b', st⟩ hsupp
          rw [PMF.mem_support_bind_iff] at hsupp
          obtain ⟨vec, hvec, hrun⟩ := hsupp
          exact hunqual s₀ s₁ stA hmem false vec hvec b' st hrun
        rw [hone, mul_one]
      · have hzero : adv.chooseSecrets (s₀, s₁, stA) = 0 :=
          (PMF.apply_eq_zero_iff _ _).mpr hmem
        simp [hzero]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, adv.chooseSecrets.tsum_coe, one_mul]
  have hreal := congrArg ENNReal.toReal heq
  simpa [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using hreal

/-- Helper adversary querying `SSS.Corrupt(j)` for all `j < k`. -/
private def corruptAllAux (m : ℕ) (G : Type) :
    (k : ℕ) → k ≤ m + 1 → ClassicalOracleAdv (corruptSSSpec (m + 1) G) Bool
  | 0, _ => pure true
  | k + 1, hk =>
    OracleComp.query (Sum.inr ⟨k, hk⟩) >>= fun _ ↦ corruptAllAux m G k (Nat.le_of_succ_le hk)

/-- **Counterexample to dropping the unqualified-adversary condition in `eq:ind-sss`
(`main.tex:1330`)**: for `(m + 1)`-out-of-`(m + 1)` additive secret sharing (for any `m : ℕ` and
finite group `G`), the adversary that queries `SSS.Corrupt(i)` for every `i : Fin (m + 1)` forces
`T = Finset.univ` (qualified), yielding `Pr[Ind-SSS = 1] = 0 ≠ 1 / 2`. -/
theorem indSSS_counterexample_qualified (m : ℕ) (G : Type) [AddCommGroup G] [Fintype G] :
    ∃ adv : IndSSSAdv (m + 1) G G,
      ((indSSSGame (additiveSSS m G) adv).succProbability : ℝ) = 0 := by
  classical
  have hcov : ∀ (k : ℕ) (hk : k ≤ m + 1) (vec : Fin (m + 1) → G) (st₀ : CorruptState (m + 1) G)
      (b' : Bool) (st : CorruptState (m + 1) G),
      (b', st) ∈ (runCorruptSSS vec (corruptAllAux m G k hk) st₀).support →
        ∀ j : Fin (m + 1), j.val < k → j ∈ st.corrupted := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ j hj; omega
    | succ k ih =>
      intro hk vec st₀ b' st hmem j hj
      have hstep : runCorruptSSS vec (corruptAllAux m G (k + 1) hk) st₀ =
          runCorruptSSS vec (corruptAllAux m G k (Nat.le_of_succ_le hk))
            ⟨insert ⟨k, hk⟩ st₀.corrupted,
              Function.update st₀.observed ⟨k, hk⟩ (some (vec ⟨k, hk⟩))⟩ := by
        unfold runCorruptSSS
        rw [corruptAllAux, OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
        simp only [corruptSSSOracle, Cslib.Probability.PMF.monad_bind_eq_bind, PMF.pure_bind]
      rw [hstep] at hmem
      by_cases hjk : j.val = k
      · have hjEq : j = ⟨k, hk⟩ := Fin.ext hjk
        rw [hjEq]
        exact runCorruptSSS_corrupted_subset vec _ _ hmem (Finset.mem_insert_self _ _)
      · exact ih (Nat.le_of_succ_le hk) vec _ b' st hmem j (by omega)
  refine ⟨⟨Unit, PMF.pure (0, 0, ()), fun _ ↦ corruptAllAux m G (m + 1) le_rfl⟩, ?_⟩
  have hzero : (indSSSGame (additiveSSS m G)
      ⟨Unit, PMF.pure (0, 0, ()), fun _ ↦ corruptAllAux m G (m + 1) le_rfl⟩) true = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro hsupp
    simp only [indSSSGame, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
      PMF.mem_support_pure_iff] at hsupp
    obtain ⟨b, _, _, rfl, vec, _, ⟨b', st⟩, hrun, hdec⟩ := hsupp
    have hunq : ¬ (additiveSSS m G).access.authorized st.corrupted :=
      ((indWinCond_eq_true_iff _ _ _ _).mp hdec).2
    apply hunq
    rw [additiveSSS, additiveAccessStructure_authorized_iff, Finset.eq_univ_iff_forall]
    exact fun j ↦ hcov (m + 1) le_rfl vec _ b' st hrun j j.isLt
  simp [Game.succProbability, hzero]

/-! ### Shift-Robustness Game `Shift-Robust-SSS` (`fig:shiftsss`) & Lemma 2 (`lem:shift-sss`) -/

/-- An adversary `A = (A₀, A₁)` against `Shift-Robust-SSS` (`fig:shiftsss`,
`main.tex:1534-1562`): `chooseSecret` (`A₀`) selects a secret `s` and internal state `stA`;
`forge` (`A₁`) adaptively queries `SSS.Corrupt` and outputs a vector
`a = (a₁, ..., a_n) ∈ (G ∪ {⊥})^n` of replacement shares (on corrupted indices) and additive
shifts (on uncorrupted indices). -/
structure ShiftSSSAdv (n : ℕ) (S : Type*) (G : Type) where
  /-- Internal state passed from `A₀` to `A₁`. -/
  StateA : Type
  /-- Stage `A₀`: selects `(s, stA)`. -/
  chooseSecret : PMF (S × StateA)
  /-- Stage `A₁`: adaptive `SSS.Corrupt` oracle adversary outputting replacement/shift `a`. -/
  forge : StateA → ClassicalOracleAdv (corruptSSSpec n G) (Fin n → Option G)

/-- Construct the modified share vector `S'` in `Shift-Robust-SSS` (`fig:shiftsss:1545-1553`,
`defn:shift-robust:963-968`): `S'_i = a_i` if `i ∈ T`, and `S'_i = S_i + a_i` if `i ∉ T`. -/
@[expose] def applyShiftVector {G : Type*} [Add G] {n : ℕ} (T : Finset (Fin n))
    (vec : Fin n → G) (a : Fin n → Option G) : Fin n → Option G :=
  fun i ↦ if i ∈ T then a i else optAdd (some (vec i)) (a i)

/-- Coordinate evaluation of `applyShiftVector`. -/
theorem applyShiftVector_apply {n : ℕ} {G : Type} [Add G]
    (T : Finset (Fin n)) (vec : Fin n → G) (a : Fin n → Option G) (i : Fin n) :
    applyShiftVector T vec a i = if i ∈ T then a i else optAdd (some (vec i)) (a i) := by
  rfl

/-- Classical Boolean winning predicate for `Shift-Robust-SSS` and `Forge-Relay`:
`Recover(S') ∉ {s, ⊥}` and the corrupted set `T` is unqualified (`fig:shiftsss:1553`,
`fig:int-relay:1594`). -/
noncomputable def forgeWinCond {n : ℕ} {S : Type*} {Y : Type}
    (sss : SecretSharingScheme n S Y) (s : S) (S' : Fin n → Option Y)
    (T : Finset (Fin n)) : Bool :=
  @decide (sss.recover S' ≠ some s ∧ sss.recover S' ≠ none ∧ ¬ sss.access.authorized T)
    (Classical.propDecidable _)

/-- Characterization of `forgeWinCond = true`. -/
theorem forgeWinCond_eq_true_iff {n : ℕ} {S : Type*} {Y : Type}
    (sss : SecretSharingScheme n S Y) (s : S) (S' : Fin n → Option Y)
    (T : Finset (Fin n)) :
    forgeWinCond sss s S' T = true ↔
      sss.recover S' ≠ some s ∧ sss.recover S' ≠ none ∧ ¬ sss.access.authorized T := by
  simp [forgeWinCond]

/-- Characterization of `forgeWinCond = false`. -/
theorem forgeWinCond_eq_false_iff {n : ℕ} {S : Type*} {Y : Type}
    (sss : SecretSharingScheme n S Y) (s : S) (S' : Fin n → Option Y)
    (T : Finset (Fin n)) :
    forgeWinCond sss s S' T = false ↔
      ¬ (sss.recover S' ≠ some s ∧ sss.recover S' ≠ none ∧ ¬ sss.access.authorized T) := by
  simp [forgeWinCond]

/-- The `Shift-Robust-SSS` security game (`fig:shiftsss`, `main.tex:1534-1562`): returns `true`
iff `Recover(S') ∉ {s, ⊥}` and `T` is unqualified. -/
noncomputable def shiftRobustSSSGame {n : ℕ} {S : Type*} {G : Type} [Add G]
    (sss : SecretSharingScheme n S G) (adv : ShiftSSSAdv n S G) : Game :=
  adv.chooseSecret.bind fun ⟨s, stA⟩ ↦
    (sss.share s).bind fun vec ↦
      (runCorruptSSS vec (adv.forge stA) (CorruptState.empty n G)).map fun ⟨a, st⟩ ↦
        forgeWinCond sss s (applyShiftVector st.corrupted vec a) st.corrupted

/-- Express `shiftRobustSSSGame` directly as a nested `PMF.bind` over secrets, shares, and
oracle execution. -/
theorem shiftRobustSSSGame_eq_bind {n : ℕ} {S : Type*} {G : Type} [Add G]
    (sss : SecretSharingScheme n S G) (adv : ShiftSSSAdv n S G) :
    shiftRobustSSSGame sss adv =
      adv.chooseSecret.bind fun ⟨s, stA⟩ ↦
        (sss.share s).bind fun vec ↦
          (runCorruptSSS vec (adv.forge stA) (CorruptState.empty n G)).map fun ⟨a, st⟩ ↦
            forgeWinCond sss s (applyShiftVector st.corrupted vec a) st.corrupted := by
  rfl

/-- Formal `δ`-shift-robustness of a secret-sharing scheme (`eq:shift-robust`,
`main.tex:1528-1532`): every adaptive adversary wins `Shift-Robust-SSS` with probability at most
`δ`. -/
@[expose] def SecretSharingScheme.IsDeltaShiftRobust {n : ℕ} {S : Type*} {G : Type} [Add G]
    (sss : SecretSharingScheme n S G) (δ : ℝ) : Prop :=
  ∀ adv : ShiftSSSAdv n S G, ((shiftRobustSSSGame sss adv).succProbability : ℝ) ≤ δ

/-- View-determined effective shift vector `Δ(a, st)` (`lem:shift-sss`, `main.tex:997`):
`Δ_i = a_i - S_i` for `i ∈ T` (using `st.observed i`) and `Δ_i = a_i` for `i ∉ T`. -/
private def effectiveShift {n : ℕ} {G : Type} [Sub G]
    (a : Fin n → Option G) (st : CorruptState n G) : Fin n → Option G :=
  fun i ↦ if i ∈ st.corrupted then optSub (a i) (st.observed i) else a i

private theorem optVecAdd_effectiveShift {n : ℕ} {G : Type} [AddCommGroup G]
    {vec : Fin n → G} {st : CorruptState n G} (hcon : st.Consistent vec)
    (a : Fin n → Option G) :
    optVecAdd (fun i ↦ some (vec i)) (effectiveShift a st) =
      applyShiftVector st.corrupted vec a := by
  funext i
  by_cases hi : i ∈ st.corrupted
  · have hobs : st.observed i = some (vec i) := (hcon i).1 hi
    cases hai : a i with
    | none => simp [optVecAdd, effectiveShift, applyShiftVector, hi, hobs, hai]
    | some x =>
      simp only [optVecAdd, effectiveShift, applyShiftVector, hi, hobs, hai, ↓reduceIte,
        optSub_some_some, optAdd_some_some, add_sub_cancel]
  · simp [optVecAdd, effectiveShift, applyShiftVector, hi]

/-- **Lemma 2** (`lem:shift-sss`, `main.tex:981-1009`): if `(Encode, Decode)` is a `δ`-AMD code
and `(Share, Recover)` is a perfectly confidential linear secret-sharing scheme over an additive
commutative group `G`, then Construction 2 (`robustSSS sss amd`) is `δ`-shift-robust against all
adaptive `Shift-Robust-SSS` adversaries. -/
theorem lem_shift_sss {n : ℕ} {S : Type*} {G : Type} [AddCommGroup G]
    {sss : SecretSharingScheme n G G} (hconf : sss.IsPerfectlyConfidential) (hlin : sss.IsLinear)
    {amd : AMDCode S G} {δ : ℝ} (hamd : amd.IsDeltaAMD δ) :
    (robustSSS sss amd).IsDeltaShiftRobust δ := by
  classical
  intro adv
  have hδ0 : 0 ≤ δ := by
    obtain ⟨⟨s₀, _⟩, _⟩ := adv.chooseSecret.support_nonempty
    have : Nonempty S := ⟨s₀⟩
    exact hamd.nonneg
  have hle : (shiftRobustSSSGame (robustSSS sss amd) adv) true ≤ ENNReal.ofReal δ := by
    rw [shiftRobustSSSGame, PMF.bind_apply]
    calc
      ∑' x : S × adv.StateA, adv.chooseSecret x * _
          ≤ ∑' x : S × adv.StateA, adv.chooseSecret x * ENNReal.ofReal δ := by
        refine tsum_le_tsum fun ⟨s, stA⟩ ↦ ?_
        gcongr
        let D (c : G) : PMF ((Fin n → Option G) × CorruptState n G) :=
          (sss.share c).bind fun vec ↦ runCorruptSSS vec (adv.forge stA) (CorruptState.empty n G)
        let winOf (c : G) (res : (Fin n → Option G) × CorruptState n G) : Prop :=
          ¬ sss.access.authorized res.2.corrupted ∧
            ∃ Δval : G, sss.recover (effectiveShift res.1 res.2) = some Δval ∧
              c ∈ amd.forgeryEvent s Δval
        have hstep (c : G) :
            ((sss.share c).bind fun vec ↦
              (runCorruptSSS vec (adv.forge stA) (CorruptState.empty n G)).map fun ⟨a, st⟩ ↦
                forgeWinCond (robustSSS sss amd) s
                  (applyShiftVector st.corrupted vec a) st.corrupted) true ≤
              ∑' res : (Fin n → Option G) × CorruptState n G,
                if winOf c res then D c res else 0 := by
          rw [PMF.bind_apply]
          have hD : ∑' res : (Fin n → Option G) × CorruptState n G,
              (if winOf c res then D c res else 0) =
              ∑' vec : Fin n → G, sss.share c vec *
                ∑' res : (Fin n → Option G) × CorruptState n G,
                  if winOf c res then
                    runCorruptSSS vec (adv.forge stA) (CorruptState.empty n G) res
                  else 0 := by
            simp_rw [D, PMF.bind_apply]
            calc
              ∑' res, (if winOf c res then ∑' vec, sss.share c vec *
                  runCorruptSSS vec (adv.forge stA) (CorruptState.empty n G) res else 0)
                = ∑' res, ∑' vec, sss.share c vec *
                    (if winOf c res then
                      runCorruptSSS vec (adv.forge stA) (CorruptState.empty n G) res
                    else 0) := by
                  refine tsum_congr fun res ↦ ?_
                  by_cases hw : winOf c res <;> simp [hw]
              _ = ∑' vec, ∑' res, sss.share c vec *
                    (if winOf c res then
                      runCorruptSSS vec (adv.forge stA) (CorruptState.empty n G) res
                    else 0) := tsum_comm
              _ = _ := by
                refine tsum_congr fun vec ↦ ENNReal.tsum_mul_left
          rw [hD]
          refine tsum_le_tsum fun vec ↦ ?_
          by_cases hvec : vec ∈ (sss.share c).support
          · gcongr
            rw [PMF.map_apply]
            refine tsum_le_tsum fun ⟨a, st⟩ ↦ ?_
            by_cases hrun : (a, st) ∈
                (runCorruptSSS vec (adv.forge stA) (CorruptState.empty n G)).support
            · have hcon : st.Consistent vec :=
                runCorruptSSS_consistent vec _ (CorruptState.consistent_empty vec) hrun
              by_cases hcond : (robustSSS sss amd).recover (applyShiftVector st.corrupted vec a) ≠
                    some s ∧
                  (robustSSS sss amd).recover (applyShiftVector st.corrupted vec a) ≠ none ∧
                  ¬ sss.access.authorized st.corrupted
              · have hrec : sss.recover (applyShiftVector st.corrupted vec a) =
                    optAdd (some c) (sss.recover (effectiveShift a st)) := by
                  rw [← optVecAdd_effectiveShift hcon a]
                  exact hlin.recover_add_share hvec (effectiveShift a st)
                have hwin : winOf c (a, st) := by
                  refine ⟨hcond.2.2, ?_⟩
                  cases hΔ : sss.recover (effectiveShift a st) with
                  | none =>
                    exfalso
                    have hnone : (robustSSS sss amd).recover
                        (applyShiftVector st.corrupted vec a) = none := by
                      simp [robustSSS, hrec, hΔ]
                    exact hcond.2.1 hnone
                  | some Δval =>
                    refine ⟨Δval, rfl, ?_⟩
                    have hdec : (robustSSS sss amd).recover
                        (applyShiftVector st.corrupted vec a) = amd.decode (c + Δval) := by
                      simp [robustSSS, hrec, hΔ]
                    exact ⟨hdec ▸ hcond.1, hdec ▸ hcond.2.1⟩
                have hfw : forgeWinCond (robustSSS sss amd) s
                    (applyShiftVector st.corrupted vec a) st.corrupted = true :=
                  (forgeWinCond_eq_true_iff _ _ _ _).mpr hcond
                simp [hfw, hwin]
              · have hfw : forgeWinCond (robustSSS sss amd) s
                    (applyShiftVector st.corrupted vec a) st.corrupted ≠ true :=
                  mt (forgeWinCond_eq_true_iff _ _ _ _).mp hcond
                simp [Ne.symm hfw]
            · have hzero :
                runCorruptSSS vec (adv.forge stA) (CorruptState.empty n G) (a, st) = 0 :=
                (PMF.apply_eq_zero_iff _ _).mpr hrun
              simp [hzero]
          · have hzero : sss.share c vec = 0 := (PMF.apply_eq_zero_iff _ _).mpr hvec
            simp [hzero]
        have hbind : ((robustSSS sss amd).share s).bind (fun vec ↦
            (runCorruptSSS vec (adv.forge stA) (CorruptState.empty n G)).map fun x ↦
              forgeWinCond (robustSSS sss amd) s
                (applyShiftVector x.2.corrupted vec x.1) x.2.corrupted) =
            (amd.encode s).bind fun c ↦
              (sss.share c).bind fun vec ↦
                (runCorruptSSS vec (adv.forge stA) (CorruptState.empty n G)).map fun ⟨a, st⟩ ↦
                  forgeWinCond (robustSSS sss amd) s
                    (applyShiftVector st.corrupted vec a) st.corrupted := by
          simp only [robustSSS, PMF.bind_bind]
        dsimp only
        rw [hbind, PMF.bind_apply]
        calc
          ∑' c : G, amd.encode s c * _
              ≤ ∑' c : G, amd.encode s c *
                  ∑' res : (Fin n → Option G) × CorruptState n G,
                    if winOf c res then D c res else 0 :=
            tsum_le_tsum fun c ↦ by gcongr; exact hstep c
          _ = ∑' c : G, ∑' res : (Fin n → Option G) × CorruptState n G,
                D 0 res * (if winOf c res then amd.encode s c else 0) := by
            refine tsum_congr fun c ↦ ?_
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun res ↦ ?_
            by_cases hw : winOf c res
            · have hD0 : D c res = D 0 res :=
                bind_runCorruptSSS_eq_of_not_authorized hconf (adv.forge stA) c 0 res hw.1
              simp only [hw, ↓reduceIte, hD0, mul_comm]
            · simp only [hw, ↓reduceIte, mul_zero]
          _ = ∑' res : (Fin n → Option G) × CorruptState n G,
                ∑' c : G, D 0 res * (if winOf c res then amd.encode s c else 0) :=
            tsum_comm
          _ = ∑' res : (Fin n → Option G) × CorruptState n G,
                D 0 res * ∑' c : G, (if winOf c res then amd.encode s c else 0) := by
            refine tsum_congr fun res ↦ ENNReal.tsum_mul_left
          _ ≤ ∑' res : (Fin n → Option G) × CorruptState n G, D 0 res * ENNReal.ofReal δ := by
            refine tsum_le_tsum fun res ↦ ?_
            gcongr
            by_cases hunq : ¬ sss.access.authorized res.2.corrupted
            · have hopt : sss.recover (effectiveShift res.1 res.2) = none ∨
                  ∃ Δval : G, sss.recover (effectiveShift res.1 res.2) = some Δval := by
                cases sss.recover (effectiveShift res.1 res.2)
                · exact Or.inl rfl
                · exact Or.inr ⟨_, rfl⟩
              rcases hopt with hΔ | ⟨Δval, hΔ⟩
              · have hzero : ∀ c : G, ¬ winOf c res := fun c hw ↦ by
                  obtain ⟨_, Δval, hEq, _⟩ := hw
                  rw [hΔ] at hEq
                  nomatch hEq
                simp [hzero]
              · have hiff (c : G) : winOf c res ↔ c ∈ amd.forgeryEvent s Δval := by
                  constructor
                  · rintro ⟨_, d', hd', hc⟩
                    rw [hΔ] at hd'
                    cases Option.some.inj hd'
                    exact hc
                  · exact fun hc ↦ ⟨hunq, Δval, hΔ, hc⟩
                have hsum : (∑' c : G, if winOf c res then amd.encode s c else 0) =
                    (amd.encode s).toOuterMeasure (amd.forgeryEvent s Δval) := by
                  rw [PMF.toOuterMeasure_apply]
                  refine tsum_congr fun c ↦ ?_
                  by_cases hc : c ∈ amd.forgeryEvent s Δval
                  · simp [hiff c, hc]
                  · simp [hiff c, hc]
                rw [hsum]
                have hbound := hamd s Δval
                have hne : (amd.encode s).toOuterMeasure (amd.forgeryEvent s Δval) ≠ ⊤ :=
                  ne_top_of_le_ne_top ENNReal.one_ne_top <| by
                    calc
                      _ ≤ (amd.encode s).toOuterMeasure Set.univ :=
                        MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
                      _ = 1 := by
                        rw [PMF.toOuterMeasure_apply]
                        simp only [Set.indicator_univ, PMF.tsum_coe]
                rw [← ENNReal.ofReal_toReal hne]
                exact ENNReal.ofReal_le_ofReal hbound
            · have hzero : ∀ c : G, ¬ winOf c res := fun _ hw ↦ hunq hw.1
              simp [hzero]
          _ = (∑' res, D 0 res) * ENNReal.ofReal δ := ENNReal.tsum_mul_right
          _ = ENNReal.ofReal δ := by rw [(D 0).tsum_coe, one_mul]
      _ = (∑' x : S × adv.StateA, adv.chooseSecret x) * ENNReal.ofReal δ :=
        ENNReal.tsum_mul_right
      _ = ENNReal.ofReal δ := by rw [adv.chooseSecret.tsum_coe, one_mul]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal hδ0] at hreal
  simpa [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using hreal

/-- Helper adversary sequentially corrupting a fixed list `L` of parties and then running a
static strategy `strat` on the observed shares. -/
private def queryListAux {n : ℕ} {G : Type} [Zero G] (A : Finset (Fin n))
    (strat : ((i : A) → G) → Fin n → Option G) :
    List (Fin n) → (Fin n → Option G) → ClassicalOracleAdv (corruptSSSpec n G) (Fin n → Option G)
  | [], obs => pure (strat fun i ↦ (obs i.1).getD 0)
  | i :: rest, obs =>
    OracleComp.query (Sum.inr i) >>= fun v ↦
      queryListAux A strat rest (Function.update obs i (some v))

/-- **Static corollary of Lemma 2** (`defn:shift-robust`, `main.tex:953-970`): for any fixed
secret `s`, any fixed unqualified set `A ⊆ Fin n`, and any deterministic strategy
`strat : ((i : A) → G) → (Fin n → Option G)` choosing replacements on `A` and shifts off `A`,
`Pr[Recover*(S') ∉ {s, ⊥}] ≤ δ`. -/
theorem lem_shift_sss_static {n : ℕ} {S : Type*} {G : Type} [AddCommGroup G]
    {sss : SecretSharingScheme n G G} (hconf : sss.IsPerfectlyConfidential) (hlin : sss.IsLinear)
    {amd : AMDCode S G} {δ : ℝ} (hamd : amd.IsDeltaAMD δ)
    (s : S) (A : Finset (Fin n)) (hA : ¬ sss.access.authorized A)
    (strat : ((i : A) → G) → Fin n → Option G) :
    (((robustSSS sss amd).share s).toOuterMeasure
      {vec | let S' := applyShiftVector A vec (strat fun i ↦ vec i.1)
             (robustSSS sss amd).recover S' ≠ some s ∧
               (robustSSS sss amd).recover S' ≠ none}).toReal ≤ δ := by
  classical
  have hrunList : ∀ (L : List (Fin n)) (vec : Fin n → G) (obs : Fin n → Option G)
      (st₀ : CorruptState n G),
      (∀ j, obs j = none ∨ obs j = some (vec j)) →
      runCorruptSSS vec (queryListAux A strat L obs) st₀ =
        PMF.pure
          (strat fun i ↦
            (if i.1 ∈ L then some (vec i.1) else obs i.1).getD 0,
            ⟨L.toFinset ∪ st₀.corrupted,
             fun j ↦ if j ∈ L then some (vec j) else st₀.observed j⟩) := by
    intro L
    induction L with
    | nil =>
      intro vec obs st₀ _
      unfold runCorruptSSS
      rw [queryListAux, OracleComp.run_interpret_pure]
      change PMF.pure _ = PMF.pure _
      simp
    | cons i rest ih =>
      intro vec obs st₀ hobs
      have hstep : runCorruptSSS vec (queryListAux A strat (i :: rest) obs) st₀ =
          runCorruptSSS vec (queryListAux A strat rest (Function.update obs i (some (vec i))))
            ⟨insert i st₀.corrupted, Function.update st₀.observed i (some (vec i))⟩ := by
        unfold runCorruptSSS
        rw [queryListAux, OracleComp.run_interpret_bind, OracleComp.run_interpret_query]
        simp only [corruptSSSOracle, Cslib.Probability.PMF.monad_bind_eq_bind, PMF.pure_bind]
      rw [hstep, ih vec (Function.update obs i (some (vec i))) _ (fun j ↦ by
        by_cases hji : j = i
        · subst hji; right; simp [Function.update_self]
        · rw [Function.update_of_ne hji]; exact hobs j)]
      apply congrArg PMF.pure
      refine Prod.ext (congrArg strat (funext fun ⟨j, hj⟩ ↦ ?_)) ?_
      · by_cases hjr : j ∈ rest
        · simp [hjr]
        · by_cases hji : j = i
          · subst hji; simp [hjr, Function.update_self]
          · simp [hjr, hji]
      · ext j
        · simp [Finset.mem_union, Finset.mem_insert]
        · by_cases hjr : j ∈ rest
          · simp [hjr]
          · by_cases hji : j = i
            · subst hji; simp [hjr, Function.update_self]
            · simp [hjr, hji]
  let adv : ShiftSSSAdv n S G :=
    ⟨Unit, PMF.pure (s, ()), fun _ ↦ queryListAux A strat A.toList (fun _ ↦ none)⟩
  have hmain := lem_shift_sss hconf hlin hamd adv
  have hgame : (shiftRobustSSSGame (robustSSS sss amd) adv) true =
      ((robustSSS sss amd).share s).toOuterMeasure
        {vec | let S' := applyShiftVector A vec (strat fun i ↦ vec i.1)
               (robustSSS sss amd).recover S' ≠ some s ∧
                 (robustSSS sss amd).recover S' ≠ none} := by
    simp only [shiftRobustSSSGame, adv, PMF.pure_bind]
    have hrun (vec : Fin n → G) :
        runCorruptSSS vec (queryListAux A strat A.toList (fun _ ↦ none))
            (CorruptState.empty n G) =
          PMF.pure (strat fun i ↦ vec i.1,
            ⟨A, fun j ↦ if j ∈ A then some (vec j) else none⟩) := by
      rw [hrunList A.toList vec (fun _ ↦ none) (CorruptState.empty n G) (fun _ ↦ Or.inl rfl)]
      apply congrArg PMF.pure
      refine Prod.ext (congrArg strat (funext fun ⟨j, hj⟩ ↦ ?_)) ?_
      · simp [Finset.mem_toList.mpr hj]
      · ext j
        · simp [CorruptState.empty]
        · simp [CorruptState.empty]
    simp_rw [hrun, PMF.pure_map]
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun vec ↦ ?_
    have hA' : ¬ (robustSSS sss amd).access.authorized A := hA
    by_cases hcond :
        (robustSSS sss amd).recover (applyShiftVector A vec (strat fun i ↦ vec i.1)) ≠ some s ∧
        (robustSSS sss amd).recover (applyShiftVector A vec (strat fun i ↦ vec i.1)) ≠ none
    · have hfw : forgeWinCond (robustSSS sss amd) s
          (applyShiftVector A vec (strat fun i ↦ vec i.1)) A = true :=
        (forgeWinCond_eq_true_iff _ _ _ _).mpr ⟨hcond.1, hcond.2, hA'⟩
      simp [hfw, hcond]
    · have hfalse : ¬ ((robustSSS sss amd).recover (applyShiftVector A vec
            (strat fun i ↦ vec i.1)) ≠ some s ∧
          (robustSSS sss amd).recover (applyShiftVector A vec (strat fun i ↦ vec i.1)) ≠ none ∧
          ¬ (robustSSS sss amd).access.authorized A) := fun h ↦ hcond ⟨h.1, h.2.1⟩
      have hnotmem : vec ∉ {vec | let S' := applyShiftVector A vec (strat fun i ↦ vec i.1)
          (robustSSS sss amd).recover S' ≠ some s ∧
            (robustSSS sss amd).recover S' ≠ none} := hcond
      rw [(forgeWinCond_eq_false_iff _ _ _ _).mpr hfalse, PMF.pure_apply,
        Set.indicator_of_notMem hnotmem]
      simp
  have hreal : ((shiftRobustSSSGame (robustSSS sss amd) adv).succProbability : ℝ) =
      (((robustSSS sss amd).share s).toOuterMeasure
        {vec | let S' := applyShiftVector A vec (strat fun i ↦ vec i.1)
               (robustSSS sss amd).recover S' ≠ some s ∧
                 (robustSSS sss amd).recover S' ≠ none}).toReal := by
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, hgame]
  linarith

/-- Non-degenerate intended-domain witness for Lemma 2 (`lem_shift_sss`): 3-out-of-3 additive
secret sharing over `(Fin 1 → ZMod 5) × ZMod 5 × ZMod 5` composed with `cdfpwAMDCode 1` is
`(2 / 5)`-shift-robust. -/
theorem robustSSS_zmod5_witness :
    (robustSSS (additiveSSS 2 ((Fin 1 → ZMod 5) × ZMod 5 × ZMod 5))
      (cdfpwAMDCode (F := ZMod 5) 1)).IsDeltaShiftRobust (2 / 5) :=
  lem_shift_sss
    (additiveSSS_isPerfectlyConfidential 2 _)
    (additiveSSS_isLinear 2 _)
    cdfpwAMDCode_zmod5_witness

end Papers.arxiv_2602_00069
