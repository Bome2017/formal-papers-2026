module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Williamson, "Secret Sharing at
   the Shannon Ceiling", arXiv:2608.17047, https://arxiv.org/abs/2608.17047. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Generic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Map
import Cslib.Probability.PMF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy Identities and Perfect Secret-Sharing Inequalities

This module formalizes Section 2 and the complexity definitions of Section 7 of
Christopher Williamson, *Secret Sharing at the Shannon Ceiling* (`arXiv:2608.17047`).

We define finite entropy-based perfect secret-sharing schemes over any monotone
`Cslib.Crypto.Protocols.SecretSharing.AccessStructure Party`, connect them to
`Cslib.Crypto.Protocols.SecretSharing.AccessScheme` (including universal existence via
`genericUniformAccessScheme` whenever `∅` is unauthorized), prove the standard conditional
entropy and conditional mutual information identities `(eq:cond-H)`–`(eq:cmi-four)` and
Lemma 1 (`lem:dealer`), and define the normalized total and maximum share complexity
measures `τ`, `σ`.

## Main definitions

* `Papers.arxiv_2608_17047.PerfectScheme`: a finite joint distribution of secret and
  shares realizing an `AccessStructure Party` with positive secret entropy, zero
  conditional entropy on authorized coalitions, and zero mutual information on
  unauthorized coalitions.
* `Papers.arxiv_2608_17047.PerfectScheme.coalitionEntropy`,
  `Papers.arxiv_2608_17047.PerfectScheme.shareEntropy`,
  `Papers.arxiv_2608_17047.PerfectScheme.condEntropy`,
  `Papers.arxiv_2608_17047.PerfectScheme.condMutualInfo`: Shannon entropies and
  conditional mutual informations of coalitions.
* `Papers.arxiv_2608_17047.PerfectScheme.normalizedTotalEntropy`,
  `Papers.arxiv_2608_17047.PerfectScheme.normalizedMaxEntropy`,
  `Papers.arxiv_2608_17047.totalComplexity`,
  `Papers.arxiv_2608_17047.maxComplexity`: normalized share-entropy complexity measures.

## Main results

* `Papers.arxiv_2608_17047.PerfectScheme.ofAccessScheme`: every `AccessScheme` paired
  with an allowed key source and positive-entropy secret prior yields a `PerfectScheme`.
* `Papers.arxiv_2608_17047.exists_perfectScheme`: every finite monotone access structure
  with `¬ Γ.authorized ∅` admits a `PerfectScheme` in arbitrary universes.
* `Papers.arxiv_2608_17047.PerfectScheme.dealer_condEntropy_ge`,
  `Papers.arxiv_2608_17047.PerfectScheme.dealer_condMutualInfo_ge`: Lemma 1
  (`lem:dealer`).
-/

public section

namespace Papers.arxiv_2608_17047

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability.PMF

section CoalitionRestrict

variable {Party : Type*} {Share : Party → Type*}

private def pairToUnion [DecidableEq Party] (U W : Finset Party) :
    ((i : ↥(U ∪ W)) → Share i.1) →
      ((i : ↥W) → Share i.1) × ((i : ↥U) → Share i.1) :=
  fun v ↦
    (fun i ↦ v ⟨i.1, Finset.mem_union_right U i.2⟩,
     fun i ↦ v ⟨i.1, Finset.mem_union_left W i.2⟩)

private theorem pairToUnion_injective [DecidableEq Party] (U W : Finset Party) :
    Function.Injective (pairToUnion (Share := Share) U W) := by
  intro v₁ v₂ h
  ext ⟨i, hi⟩
  rcases Finset.mem_union.mp hi with hiU | hiW
  · exact congrFun (congrArg Prod.snd h) ⟨i, hiU⟩
  · exact congrFun (congrArg Prod.fst h) ⟨i, hiW⟩

private def tripleToUnion [DecidableEq Party] (U V W : Finset Party) :
    ((i : ↥(U ∪ V ∪ W)) → Share i.1) →
      ((i : ↥W) → Share i.1) × ((i : ↥U) → Share i.1) × ((i : ↥V) → Share i.1) :=
  fun v ↦
    (fun i ↦ v ⟨i.1, Finset.mem_union_right (U ∪ V) i.2⟩,
     fun i ↦ v ⟨i.1, Finset.mem_union_left W (Finset.mem_union_left V i.2)⟩,
     fun i ↦ v ⟨i.1, Finset.mem_union_left W (Finset.mem_union_right U i.2)⟩)

private theorem tripleToUnion_injective [DecidableEq Party] (U V W : Finset Party) :
    Function.Injective (tripleToUnion (Share := Share) U V W) := by
  intro v₁ v₂ h
  ext ⟨i, hi⟩
  rcases Finset.mem_union.mp hi with hiUV | hiW
  · rcases Finset.mem_union.mp hiUV with hiU | hiV
    · exact congrFun (congrArg (fun t ↦ t.2.1) h) ⟨i, hiU⟩
    · exact congrFun (congrArg (fun t ↦ t.2.2) h) ⟨i, hiV⟩
  · exact congrFun (congrArg Prod.fst h) ⟨i, hiW⟩

private theorem entropy_map_pair_restrict [DecidableEq Party] [∀ a, Finite (Share a)]
    {Ω : Type*} (ν : PMF Ω) (Z : Ω → (a : Party) → Share a) (U W : Finset Party) :
    entropy (ν.map fun ω ↦ (W.restrict (Z ω), U.restrict (Z ω))) =
      entropy (ν.map fun ω ↦ (U ∪ W).restrict (Z ω)) :=
  entropy_map_eq_of_comp ν (F := fun ω ↦ (U ∪ W).restrict (Z ω))
    (G := fun ω ↦ (W.restrict (Z ω), U.restrict (Z ω)))
    (e := pairToUnion U W) (pairToUnion_injective U W) (fun _ _ ↦ rfl)

private theorem entropy_map_triple_restrict [DecidableEq Party] [∀ a, Finite (Share a)]
    {Ω : Type*} (ν : PMF Ω) (Z : Ω → (a : Party) → Share a) (U V W : Finset Party) :
    entropy (ν.map fun ω ↦ (W.restrict (Z ω), U.restrict (Z ω), V.restrict (Z ω))) =
      entropy (ν.map fun ω ↦ (U ∪ V ∪ W).restrict (Z ω)) :=
  entropy_map_eq_of_comp ν (F := fun ω ↦ (U ∪ V ∪ W).restrict (Z ω))
    (G := fun ω ↦ (W.restrict (Z ω), U.restrict (Z ω), V.restrict (Z ω)))
    (e := tripleToUnion U V W) (tripleToUnion_injective U V W) (fun _ _ ↦ rfl)

private theorem entropy_map_secret_pair_restrict [DecidableEq Party]
    {Secret : Type*} [Finite Secret] [∀ a, Finite (Share a)]
    (ν : PMF (Secret × ((a : Party) → Share a))) (U W : Finset Party) :
    entropy (ν.map fun x ↦ ((W.restrict x.2, x.1), U.restrict x.2)) =
      entropy (ν.map fun x ↦ ((U ∪ W).restrict x.2, x.1)) := by
  let e : (((i : ↥(U ∪ W)) → Share i.1) × Secret) →
      (((i : ↥W) → Share i.1) × Secret) × ((i : ↥U) → Share i.1) :=
    fun p ↦ ((fun i ↦ p.1 ⟨i.1, Finset.mem_union_right U i.2⟩, p.2),
      fun i ↦ p.1 ⟨i.1, Finset.mem_union_left W i.2⟩)
  have he : Function.Injective e := by
    intro p₁ p₂ h
    refine Prod.ext ?_ (congrArg (fun t ↦ t.1.2) h)
    ext ⟨i, hi⟩
    rcases Finset.mem_union.mp hi with hiU | hiW
    · exact congrFun (congrArg Prod.snd h) ⟨i, hiU⟩
    · exact congrFun (congrArg (fun t ↦ t.1.1) h) ⟨i, hiW⟩
  exact entropy_map_eq_of_comp ν (F := fun x ↦ ((U ∪ W).restrict x.2, x.1))
    (G := fun x ↦ ((W.restrict x.2, x.1), U.restrict x.2)) he (fun _ _ ↦ rfl)

private theorem entropy_map_secret_triple_restrict [DecidableEq Party]
    {Secret : Type*} [Finite Secret] [∀ a, Finite (Share a)]
    (ν : PMF (Secret × ((a : Party) → Share a))) (U V W : Finset Party) :
    entropy (ν.map fun x ↦ ((W.restrict x.2, x.1), U.restrict x.2, V.restrict x.2)) =
      entropy (ν.map fun x ↦ ((U ∪ V ∪ W).restrict x.2, x.1)) := by
  let e : (((i : ↥(U ∪ V ∪ W)) → Share i.1) × Secret) →
      (((i : ↥W) → Share i.1) × Secret) ×
        ((i : ↥U) → Share i.1) × ((i : ↥V) → Share i.1) :=
    fun p ↦
      ((fun i ↦ p.1 ⟨i.1, Finset.mem_union_right (U ∪ V) i.2⟩, p.2),
       fun i ↦ p.1 ⟨i.1, Finset.mem_union_left W (Finset.mem_union_left V i.2)⟩,
       fun i ↦ p.1 ⟨i.1, Finset.mem_union_left W (Finset.mem_union_right U i.2)⟩)
  have he : Function.Injective e := by
    intro p₁ p₂ h
    refine Prod.ext ?_ (congrArg (fun t ↦ t.1.2) h)
    ext ⟨i, hi⟩
    rcases Finset.mem_union.mp hi with hiUV | hiW
    · rcases Finset.mem_union.mp hiUV with hiU | hiV
      · exact congrFun (congrArg (fun t ↦ t.2.1) h) ⟨i, hiU⟩
      · exact congrFun (congrArg (fun t ↦ t.2.2) h) ⟨i, hiV⟩
    · exact congrFun (congrArg (fun t ↦ t.1.1) h) ⟨i, hiW⟩
  exact entropy_map_eq_of_comp ν (F := fun x ↦ ((U ∪ V ∪ W).restrict x.2, x.1))
    (G := fun x ↦ ((W.restrict x.2, x.1), U.restrict x.2, V.restrict x.2)) he (fun _ _ ↦ rfl)

end CoalitionRestrict

/-- A finite entropy-based perfect secret-sharing scheme realizing a monotone access structure
`Γ`: a joint distribution of a secret `S` and shares `(Z_a)_{a ∈ Party}` with `H(S) > 0`,
`H(S | Z_A) = 0` for every authorized coalition `A`, and `I(S; Z_A) = 0` for every unauthorized
coalition `A`. -/
structure PerfectScheme {Party : Type*} (Γ : AccessStructure Party)
    (Secret : Type*) (Share : Party → Type*) [Finite Secret] [∀ a, Finite (Share a)] where
  /-- Joint distribution of the secret and all participant shares. -/
  joint : PMF (Secret × ((a : Party) → Share a))
  /-- The secret carries strictly positive Shannon entropy (`H(S) > 0`). -/
  secret_entropy_pos : 0 < entropy (joint.map Prod.fst)
  /-- Perfect correctness: every authorized coalition determines the secret (`H(S | Z_A) = 0`). -/
  correct : ∀ A : Finset Party, Γ.authorized A →
    conditionalEntropy (joint.map fun x ↦ (A.restrict x.2, x.1)) = 0
  /-- Perfect privacy: every unauthorized coalition has zero mutual information with the secret
  (`I(S; Z_A) = 0`). -/
  private_unauth : ∀ A : Finset Party, ¬ Γ.authorized A →
    mutualInfo (joint.map fun x ↦ (x.1, A.restrict x.2)) = 0

namespace PerfectScheme

section BasicAPI

variable {Party Secret : Type*} {Share : Party → Type*}
variable [Finite Secret] [∀ a, Finite (Share a)] {Γ : AccessStructure Party}

/-- Shannon entropy `H(S)` of the secret, in bits. -/
noncomputable def secretEntropy (sch : PerfectScheme Γ Secret Share) : ℝ :=
  entropy (sch.joint.map Prod.fst)

/-- Joint Shannon entropy `H(Z_A)` of the shares held by coalition `A`, in bits. -/
noncomputable def coalitionEntropy (sch : PerfectScheme Γ Secret Share) (A : Finset Party) : ℝ :=
  entropy (sch.joint.map fun x ↦ A.restrict x.2)

/-- Shannon entropy `H(Z_a)` of participant `a`'s share, in bits. -/
noncomputable def shareEntropy (sch : PerfectScheme Γ Secret Share) (a : Party) : ℝ :=
  entropy (sch.joint.map fun x ↦ x.2 a)

/-- Conditional Shannon entropy `H(Z_U | Z_W)` of coalition `U`'s shares given coalition `W`'s
shares, in bits. -/
noncomputable def condEntropy (sch : PerfectScheme Γ Secret Share) (U W : Finset Party) : ℝ :=
  conditionalEntropy (sch.joint.map fun x ↦ (W.restrict x.2, U.restrict x.2))

/-- Conditional mutual information `I(Z_U; Z_V | Z_W)` between coalitions `U` and `V` given `W`,
in bits. -/
noncomputable def condMutualInfo (sch : PerfectScheme Γ Secret Share)
    (U V W : Finset Party) : ℝ :=
  Cslib.Probability.PMF.condMutualInfo
    (sch.joint.map fun x ↦ (W.restrict x.2, U.restrict x.2, V.restrict x.2))

/-- The secret has strictly positive entropy. -/
theorem secretEntropy_pos (sch : PerfectScheme Γ Secret Share) : 0 < sch.secretEntropy :=
  sch.secret_entropy_pos

/-- Coalition entropy is nonnegative. -/
theorem coalitionEntropy_nonneg (sch : PerfectScheme Γ Secret Share) (A : Finset Party) :
    0 ≤ sch.coalitionEntropy A :=
  entropy_nonneg _

/-- Share entropy is nonnegative. -/
theorem shareEntropy_nonneg (sch : PerfectScheme Γ Secret Share) (a : Party) :
    0 ≤ sch.shareEntropy a :=
  entropy_nonneg _

/-- Conditional coalition entropy is nonnegative (`H(U | W) ≥ 0`). -/
theorem condEntropy_nonneg (sch : PerfectScheme Γ Secret Share) (U W : Finset Party) :
    0 ≤ sch.condEntropy U W :=
  conditionalEntropy_nonneg _

/-- Conditional mutual information between coalitions is nonnegative (`I(U; V | W) ≥ 0`). -/
theorem condMutualInfo_nonneg (sch : PerfectScheme Γ Secret Share) (U V W : Finset Party) :
    0 ≤ sch.condMutualInfo U V W :=
  Cslib.Probability.PMF.condMutualInfo_nonneg _

/-- The empty coalition carries zero entropy (`H(∅) = 0`). -/
@[simp]
theorem coalitionEntropy_empty (sch : PerfectScheme Γ Secret Share) :
    sch.coalitionEntropy ∅ = 0 :=
  entropy_eq_zero_of_subsingleton_support _ fun _ _ _ _ ↦
    funext fun i ↦ absurd i.2 (Finset.notMem_empty _)

/-- A singleton coalition `{a}` has the same entropy as participant `a`'s share
(`H({a}) = H(a)`). -/
@[simp]
theorem coalitionEntropy_singleton (sch : PerfectScheme Γ Secret Share) (a : Party) :
    sch.coalitionEntropy {a} = sch.shareEntropy a := by
  let e : ((i : ↥({a} : Finset Party)) → Share i.1) → Share a :=
    fun v ↦ v ⟨a, Finset.mem_singleton_self a⟩
  have he : Function.Injective e := fun v₁ v₂ h ↦ funext fun ⟨b, hb⟩ ↦ by
    obtain rfl := Finset.mem_singleton.mp hb
    exact h
  exact (entropy_map_eq_of_comp sch.joint (F := fun x ↦ ({a} : Finset Party).restrict x.2)
    (G := fun x ↦ x.2 a) he (fun _ _ ↦ rfl)).symm

/-- Chain-rule identity `(eq:cond-H)`: `H(U | W) = H(U ∪ W) - H(W)`. -/
theorem condEntropy_eq_sub [DecidableEq Party] (sch : PerfectScheme Γ Secret Share)
    (U W : Finset Party) :
    sch.condEntropy U W = sch.coalitionEntropy (U ∪ W) - sch.coalitionEntropy W := by
  unfold condEntropy coalitionEntropy
  rw [conditionalEntropy, PMF.map_comp]
  have hpair := entropy_map_pair_restrict sch.joint Prod.snd U W
  simpa only [Function.comp_def] using
    congrArg (· - entropy (sch.joint.map fun x ↦ W.restrict x.2)) hpair

/-- Four-term identity `(eq:cmi-four)`:
`I(U; V | W) = H(U ∪ W) + H(V ∪ W) - H(W) - H(U ∪ V ∪ W)`. -/
theorem condMutualInfo_eq_four [DecidableEq Party] (sch : PerfectScheme Γ Secret Share)
    (U V W : Finset Party) :
    sch.condMutualInfo U V W =
      sch.coalitionEntropy (U ∪ W) + sch.coalitionEntropy (V ∪ W) -
        sch.coalitionEntropy W - sch.coalitionEntropy (U ∪ V ∪ W) := by
  unfold condMutualInfo coalitionEntropy
  rw [condMutualInfo_map,
    entropy_map_pair_restrict sch.joint Prod.snd U W,
    entropy_map_pair_restrict sch.joint Prod.snd V W,
    entropy_map_triple_restrict sch.joint Prod.snd U V W]
  ring

/-- Conditional mutual information identity `(eq:cmi-one)`:
`I(U; V | W) = H(U | W) - H(U | V ∪ W)`. -/
theorem condMutualInfo_eq_sub [DecidableEq Party] (sch : PerfectScheme Γ Secret Share)
    (U V W : Finset Party) :
    sch.condMutualInfo U V W = sch.condEntropy U W - sch.condEntropy U (V ∪ W) := by
  rw [condMutualInfo_eq_four, condEntropy_eq_sub, condEntropy_eq_sub, Finset.union_assoc]
  ring

/-- Conditioning cannot increase coalition entropy: `H(U | W) ≤ H(U)`. -/
theorem condEntropy_le_coalitionEntropy (sch : PerfectScheme Γ Secret Share)
    (U W : Finset Party) :
    sch.condEntropy U W ≤ sch.coalitionEntropy U := by
  classical
  have h := sch.condMutualInfo_nonneg U W ∅
  rw [sch.condMutualInfo_eq_four, Finset.union_empty, Finset.union_empty, Finset.union_empty,
    sch.coalitionEntropy_empty] at h
  rw [sch.condEntropy_eq_sub]
  linarith

/-- For an unauthorized coalition `A`, perfect privacy gives `H(S | Z_A) = H(S)`. -/
theorem secretCondEntropy_eq_of_not_authorized (sch : PerfectScheme Γ Secret Share)
    {A : Finset Party} (hA : ¬ Γ.authorized A) :
    conditionalEntropy (sch.joint.map fun x ↦ (A.restrict x.2, x.1)) = sch.secretEntropy := by
  have hmi := sch.private_unauth A hA
  rw [mutualInfo_map] at hmi
  have hswap : entropy (sch.joint.map fun x ↦ (A.restrict x.2, x.1)) =
      entropy (sch.joint.map fun x ↦ (x.1, A.restrict x.2)) :=
    entropy_map_eq_of_comp sch.joint (F := fun x ↦ (x.1, A.restrict x.2))
      (G := fun x ↦ (A.restrict x.2, x.1)) Prod.swap_injective (fun _ _ ↦ rfl)
  rw [conditionalEntropy, PMF.map_comp, hswap]
  change entropy (sch.joint.map fun x ↦ (x.1, A.restrict x.2)) -
      entropy (sch.joint.map fun x ↦ A.restrict x.2) = entropy (sch.joint.map Prod.fst)
  linarith

/-- **Lemma 1(1)** (`lem:dealer`): If `A` is unauthorized and `A ∪ {a}` is authorized in a
perfect secret-sharing scheme, then `H(a | A) ≥ H(S)`. -/
theorem dealer_condEntropy_ge [DecidableEq Party] (sch : PerfectScheme Γ Secret Share)
    {A : Finset Party} {a : Party}
    (hA : ¬ Γ.authorized A) (hAa : Γ.authorized (insert a A)) :
    sch.secretEntropy ≤ sch.condEntropy {a} A := by
  have h1 : conditionalEntropy (sch.joint.map fun x ↦ (A.restrict x.2, x.1)) =
      sch.secretEntropy :=
    sch.secretCondEntropy_eq_of_not_authorized hA
  have h2 : conditionalEntropy (sch.joint.map fun x ↦ ((insert a A).restrict x.2, x.1)) = 0 :=
    sch.correct (insert a A) hAa
  have hle : Cslib.Probability.PMF.condMutualInfo
      (sch.joint.map fun x ↦ (A.restrict x.2, x.1, ({a} : Finset Party).restrict x.2)) ≤
      sch.condEntropy {a} A := by
    have hc := condMutualInfo_le_conditionalEntropy_snd
      (sch.joint.map fun x ↦ (A.restrict x.2, x.1, ({a} : Finset Party).restrict x.2))
    rw [PMF.map_comp] at hc
    exact hc
  rw [condMutualInfo_map] at hle
  have hpair :
      entropy (sch.joint.map fun x ↦ (A.restrict x.2, ({a} : Finset Party).restrict x.2)) =
        sch.coalitionEntropy (insert a A) := by
    unfold coalitionEntropy
    simpa only [Finset.singleton_union] using
      entropy_map_pair_restrict sch.joint Prod.snd {a} A
  have htriple :
      entropy (sch.joint.map fun x ↦ (A.restrict x.2, x.1, ({a} : Finset Party).restrict x.2)) =
        entropy (sch.joint.map fun x ↦ ((insert a A).restrict x.2, x.1)) := by
    have h1' :
        entropy (sch.joint.map fun x ↦ (A.restrict x.2, x.1, ({a} : Finset Party).restrict x.2)) =
          entropy (sch.joint.map fun x ↦
            ((A.restrict x.2, x.1), ({a} : Finset Party).restrict x.2)) :=
      entropy_map_eq_of_comp sch.joint
        (F := fun x ↦ ((A.restrict x.2, x.1), ({a} : Finset Party).restrict x.2))
        (e := fun t ↦ (t.1.1, t.1.2, t.2))
        (Equiv.prodAssoc _ _ _).injective (fun _ _ ↦ rfl)
    rw [h1', entropy_map_secret_pair_restrict sch.joint {a} A, Finset.singleton_union]
  rw [conditionalEntropy, PMF.map_comp] at h1 h2
  change entropy (sch.joint.map fun x ↦ (A.restrict x.2, x.1)) - sch.coalitionEntropy A =
      sch.secretEntropy at h1
  change entropy (sch.joint.map fun x ↦ ((insert a A).restrict x.2, x.1)) -
      sch.coalitionEntropy (insert a A) = 0 at h2
  rw [hpair, htriple] at hle
  change entropy (sch.joint.map fun x ↦ (A.restrict x.2, x.1)) +
      sch.coalitionEntropy (insert a A) -
      entropy (sch.joint.map fun x ↦ ((insert a A).restrict x.2, x.1)) -
      sch.coalitionEntropy A ≤ sch.condEntropy {a} A at hle
  linarith

/-- Consequence of Lemma 1(1) and conditioning not increasing entropy: if `A` is unauthorized and
`A ∪ {a}` is authorized, then `H(a) ≥ H(S)`. -/
theorem dealer_shareEntropy_ge [DecidableEq Party] (sch : PerfectScheme Γ Secret Share)
    {A : Finset Party} {a : Party}
    (hA : ¬ Γ.authorized A) (hAa : Γ.authorized (insert a A)) :
    sch.secretEntropy ≤ sch.shareEntropy a := by
  calc sch.secretEntropy
    _ ≤ sch.condEntropy {a} A := sch.dealer_condEntropy_ge hA hAa
    _ ≤ sch.coalitionEntropy {a} := sch.condEntropy_le_coalitionEntropy {a} A
    _ = sch.shareEntropy a := sch.coalitionEntropy_singleton a

/-- **Lemma 1(2)** (`lem:dealer`): If `A` is unauthorized while both `A ∪ {a}` and `A ∪ {b}` are
authorized in a perfect secret-sharing scheme, then `I(a; b | A) ≥ H(S)`. (This holds without
requiring `a ≠ b`.) -/
theorem dealer_condMutualInfo_ge [DecidableEq Party] (sch : PerfectScheme Γ Secret Share)
    {A : Finset Party} {a b : Party}
    (hA : ¬ Γ.authorized A)
    (hAa : Γ.authorized (insert a A))
    (hAb : Γ.authorized (insert b A)) :
    sch.secretEntropy ≤ sch.condMutualInfo {a} {b} A := by
  have hAab : Γ.authorized ({a} ∪ {b} ∪ A) :=
    Γ.mono (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · exact Finset.mem_union_left A (Finset.mem_union_left {b} (Finset.mem_singleton_self _))
      · exact Finset.mem_union_right _ hxA) hAa
  have hS_A : conditionalEntropy (sch.joint.map fun x ↦ (A.restrict x.2, x.1)) =
      sch.secretEntropy :=
    sch.secretCondEntropy_eq_of_not_authorized hA
  have hS_Aa : conditionalEntropy (sch.joint.map fun x ↦ ((insert a A).restrict x.2, x.1)) = 0 :=
    sch.correct (insert a A) hAa
  have hS_Ab : conditionalEntropy (sch.joint.map fun x ↦ ((insert b A).restrict x.2, x.1)) = 0 :=
    sch.correct (insert b A) hAb
  have hS_Aab :
      conditionalEntropy (sch.joint.map fun x ↦ (({a} ∪ {b} ∪ A).restrict x.2, x.1)) = 0 :=
    sch.correct ({a} ∪ {b} ∪ A) hAab
  rw [conditionalEntropy, PMF.map_comp] at hS_A hS_Aa hS_Ab hS_Aab
  change entropy (sch.joint.map fun x ↦ (A.restrict x.2, x.1)) - sch.coalitionEntropy A =
      sch.secretEntropy at hS_A
  change entropy (sch.joint.map fun x ↦ ((insert a A).restrict x.2, x.1)) -
      sch.coalitionEntropy (insert a A) = 0 at hS_Aa
  change entropy (sch.joint.map fun x ↦ ((insert b A).restrict x.2, x.1)) -
      sch.coalitionEntropy (insert b A) = 0 at hS_Ab
  change entropy (sch.joint.map fun x ↦ (({a} ∪ {b} ∪ A).restrict x.2, x.1)) -
      sch.coalitionEntropy ({a} ∪ {b} ∪ A) = 0 at hS_Aab
  have hAS : 0 ≤ Cslib.Probability.PMF.condMutualInfo
      (sch.joint.map fun x ↦
        ((A.restrict x.2, x.1), ({a} : Finset Party).restrict x.2,
          ({b} : Finset Party).restrict x.2)) :=
    Cslib.Probability.PMF.condMutualInfo_nonneg _
  rw [condMutualInfo_map,
    entropy_map_secret_pair_restrict sch.joint {a} A,
    entropy_map_secret_pair_restrict sch.joint {b} A,
    entropy_map_secret_triple_restrict sch.joint {a} {b} A,
    Finset.singleton_union, Finset.singleton_union] at hAS
  rw [sch.condMutualInfo_eq_four, Finset.singleton_union, Finset.singleton_union]
  linarith

end BasicAPI

section ComplexityMeasures

variable {Party Secret : Type*} {Share : Party → Type*}
variable [Finite Secret] [∀ a, Finite (Share a)] {Γ : AccessStructure Party}

/-- Normalized total share entropy `τ(Π) = (∑_{a ∈ P} H(Z_a)) / H(S)`. -/
noncomputable def normalizedTotalEntropy [Fintype Party] (sch : PerfectScheme Γ Secret Share) :
    ℝ :=
  (∑ a : Party, sch.shareEntropy a) / sch.secretEntropy

/-- Normalized maximum share entropy `σ(Π) = (max_{a ∈ P} H(Z_a)) / H(S)`. -/
noncomputable def normalizedMaxEntropy [Fintype Party] [Nonempty Party]
    (sch : PerfectScheme Γ Secret Share) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun a : Party ↦ sch.shareEntropy a) / sch.secretEntropy

/-- Normalized total share entropy is nonnegative. -/
theorem normalizedTotalEntropy_nonneg [Fintype Party] (sch : PerfectScheme Γ Secret Share) :
    0 ≤ sch.normalizedTotalEntropy :=
  div_nonneg (Finset.sum_nonneg fun a _ ↦ sch.shareEntropy_nonneg a) sch.secretEntropy_pos.le

/-- Normalized maximum share entropy is nonnegative. -/
theorem normalizedMaxEntropy_nonneg [Fintype Party] [Nonempty Party]
    (sch : PerfectScheme Γ Secret Share) :
    0 ≤ sch.normalizedMaxEntropy := by
  unfold normalizedMaxEntropy
  refine div_nonneg ?_ sch.secretEntropy_pos.le
  obtain ⟨a⟩ := ‹Nonempty Party›
  exact (sch.shareEntropy_nonneg a).trans
    (Finset.le_sup' (f := fun a : Party ↦ sch.shareEntropy a) (Finset.mem_univ a))

/-- Lower-bound characterization for `τ(Π)`:
`c ≤ τ(Π) ↔ c * H(S) ≤ ∑ a, H(Z_a)`. -/
theorem le_normalizedTotalEntropy_iff [Fintype Party] (sch : PerfectScheme Γ Secret Share)
    (c : ℝ) :
    c ≤ sch.normalizedTotalEntropy ↔ c * sch.secretEntropy ≤ ∑ a : Party, sch.shareEntropy a := by
  unfold normalizedTotalEntropy
  exact le_div_iff₀ sch.secretEntropy_pos

/-- Lower-bound characterization for `σ(Π)`:
`c ≤ σ(Π) ↔ c * H(S) ≤ max_{a} H(Z_a)`. -/
theorem le_normalizedMaxEntropy_iff [Fintype Party] [Nonempty Party]
    (sch : PerfectScheme Γ Secret Share) (c : ℝ) :
    c ≤ sch.normalizedMaxEntropy ↔
      c * sch.secretEntropy ≤
        Finset.univ.sup' Finset.univ_nonempty fun a : Party ↦ sch.shareEntropy a := by
  unfold normalizedMaxEntropy
  exact le_div_iff₀ sch.secretEntropy_pos

/-- Upper bound on `τ(Π)` from pointwise upper bounds on share entropies. -/
theorem normalizedTotalEntropy_le_div [Fintype Party] (sch : PerfectScheme Γ Secret Share)
    (b : Party → ℝ) (hb : ∀ a : Party, sch.shareEntropy a ≤ b a) :
    sch.normalizedTotalEntropy ≤ (∑ a : Party, b a) / sch.secretEntropy :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ ↦ hb a) sch.secretEntropy_pos.le

/-- Upper bound on `σ(Π)` from pointwise upper bounds on share entropies. -/
theorem normalizedMaxEntropy_le_div [Fintype Party] [Nonempty Party]
    (sch : PerfectScheme Γ Secret Share)
    (b : Party → ℝ) (hb : ∀ a : Party, sch.shareEntropy a ≤ b a) :
    sch.normalizedMaxEntropy ≤
      (Finset.univ.sup' Finset.univ_nonempty b) / sch.secretEntropy :=
  div_le_div_of_nonneg_right
    (Finset.sup'_le _ _ fun a _ ↦ (hb a).trans (Finset.le_sup' b (Finset.mem_univ a)))
    sch.secretEntropy_pos.le

end ComplexityMeasures

section FintypeEntropyBounds

variable {Party Secret : Type*} {Share : Party → Type*} {Γ : AccessStructure Party}

/-- A uniform secret on a finite alphabet has entropy `log₂ |Secret|`. -/
theorem secretEntropy_eq_logb_card [Fintype Secret] [Nonempty Secret] [∀ a, Finite (Share a)]
    (sch : PerfectScheme Γ Secret Share)
    (hunif : sch.joint.map Prod.fst = uniformOfFintype Secret) :
    sch.secretEntropy = Real.logb 2 (Fintype.card Secret) := by
  unfold secretEntropy
  rw [hunif, entropy_uniform]

/-- Each participant's share entropy is at most `log₂ |Share a|`. -/
theorem shareEntropy_le_logb_card [Finite Secret] [∀ a, Fintype (Share a)]
    (sch : PerfectScheme Γ Secret Share) (a : Party) :
    sch.shareEntropy a ≤ Real.logb 2 (Fintype.card (Share a)) :=
  entropy_le_log_card _

end FintypeEntropyBounds

section AccessSchemeBridge

/-- The joint distribution of secret and all shares induced by a `CslibFrontier` `AccessScheme`,
an allowed key source `K`, and a secret distribution `secretDist`. -/
noncomputable def jointOfAccessScheme {Secret Key Party : Type*} {Share : Party → Type*}
    (scheme : AccessScheme Secret Key Party Share)
    (K : PMF Key) (secretDist : PMF Secret) :
    PMF (Secret × ((a : Party) → Share a)) :=
  secretDist.bind fun m ↦ K.map fun k ↦ (m, scheme.share k m)

private theorem map_fst_jointOfAccessScheme {Secret Key Party : Type*} {Share : Party → Type*}
    (scheme : AccessScheme Secret Key Party Share)
    (K : PMF Key) (secretDist : PMF Secret) :
    (jointOfAccessScheme scheme K secretDist).map Prod.fst = secretDist := by
  simp only [jointOfAccessScheme, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst (m : Secret) : K.map (fun _ ↦ m) = PMF.pure m := PMF.map_const K m
  simp only [hconst, PMF.bind_pure]

private theorem map_secret_restrict_jointOfAccessScheme {Secret Key Party : Type*}
    {Share : Party → Type*}
    (scheme : AccessScheme Secret Key Party Share)
    (K : PMF Key) (secretDist : PMF Secret) (A : Finset Party) :
    (jointOfAccessScheme scheme K secretDist).map (fun x ↦ (x.1, A.restrict x.2)) =
      jointSecretView K scheme.share A secretDist := by
  simp only [jointOfAccessScheme, jointSecretView, AccessStructure.viewDistOf,
    PMF.map_bind, PMF.map_comp]
  rfl

private theorem map_restrict_secret_jointOfAccessScheme {Secret Key Party : Type*}
    {Share : Party → Type*}
    (scheme : AccessScheme Secret Key Party Share)
    (K : PMF Key) (secretDist : PMF Secret) (A : Finset Party) :
    (jointOfAccessScheme scheme K secretDist).map (fun x ↦ (A.restrict x.2, x.1)) =
      (jointSecretView K scheme.share A secretDist).map Prod.swap := by
  rw [← map_secret_restrict_jointOfAccessScheme, PMF.map_comp]
  rfl

/-- Every `Cslib.Crypto.Protocols.SecretSharing.AccessScheme` paired with an allowed key source
`K ∈ scheme.sources` and a positive-entropy secret prior `secretDist` yields a `PerfectScheme`
for `scheme.access`. -/
noncomputable def ofAccessScheme {Secret Key Party : Type*} {Share : Party → Type*}
    [Finite Secret] [∀ a, Finite (Share a)]
    (scheme : AccessScheme Secret Key Party Share)
    {K : PMF Key} (hK : K ∈ scheme.sources)
    (secretDist : PMF Secret) (hpos : 0 < entropy secretDist) :
    PerfectScheme scheme.access Secret Share where
  joint := jointOfAccessScheme scheme K secretDist
  secret_entropy_pos := by rwa [map_fst_jointOfAccessScheme]
  correct A hA := by
    rw [map_restrict_secret_jointOfAccessScheme]
    exact scheme.conditionalEntropy_secret_given_view_eq_zero K hA secretDist
  private_unauth A hA := by
    rw [map_secret_restrict_jointOfAccessScheme]
    exact scheme.mutualInfo_view_eq_zero hK hA secretDist

/-- Secret entropy of `ofAccessScheme` equals `entropy secretDist`. -/
theorem secretEntropy_ofAccessScheme {Secret Key Party : Type*} {Share : Party → Type*}
    [Finite Secret] [∀ a, Finite (Share a)]
    (scheme : AccessScheme Secret Key Party Share)
    {K : PMF Key} (hK : K ∈ scheme.sources)
    (secretDist : PMF Secret) (hpos : 0 < entropy secretDist) :
    (ofAccessScheme scheme hK secretDist hpos).secretEntropy = entropy secretDist := by
  unfold secretEntropy ofAccessScheme
  rw [map_fst_jointOfAccessScheme]

/-- Pull back a `PerfectScheme` along an equivalence of party types `e : Party' ≃ Party`. -/
noncomputable def relabelParty {Party Party' Secret : Type*}
    {Share : Party → Type*} [Finite Secret] [∀ a, Finite (Share a)]
    {Γ : AccessStructure Party}
    (sch : PerfectScheme Γ Secret Share) (e : Party' ≃ Party) :
    PerfectScheme
      ({ authorized := fun A ↦ Γ.authorized (A.map e.toEmbedding)
         mono := fun _ _ hAB hA ↦ Γ.mono (Finset.map_subset_map.mpr hAB) hA })
      Secret (fun a' ↦ Share (e a')) where
  joint := sch.joint.map fun x ↦ (x.1, fun a' ↦ x.2 (e a'))
  secret_entropy_pos := by
    rw [PMF.map_comp]
    exact sch.secret_entropy_pos
  correct A hA := by
    rw [PMF.map_comp, conditionalEntropy, PMF.map_comp]
    let fA : ((i : ↥(A.map e.toEmbedding)) → Share i.1) → ((i' : ↥A) → Share (e i'.1)) :=
      fun v i' ↦ v ⟨e i'.1, Finset.mem_map_of_mem e.toEmbedding i'.2⟩
    have hfA : Function.Injective fA := by
      intro v₁ v₂ h
      ext ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact congrFun h ⟨x, hx⟩
    have h1 := entropy_map_eq_of_comp sch.joint
      (F := fun x ↦ ((A.map e.toEmbedding).restrict x.2, x.1))
      (G := (fun x ↦ (A.restrict x.2, x.1)) ∘ fun x ↦ (x.1, fun a' ↦ x.2 (e a')))
      (e := Prod.map fA id) (hfA.prodMap Function.injective_id) (fun _ _ ↦ rfl)
    have h2 := entropy_map_eq_of_comp sch.joint
      (F := fun x ↦ (A.map e.toEmbedding).restrict x.2)
      (G := Prod.fst ∘ (fun x ↦ (A.restrict x.2, x.1)) ∘ fun x ↦ (x.1, fun a' ↦ x.2 (e a')))
      (e := fA) hfA (fun _ _ ↦ rfl)
    rw [h1, h2]
    simpa only [conditionalEntropy, PMF.map_comp, Function.comp_def] using
      sch.correct (A.map e.toEmbedding) hA
  private_unauth A hA := by
    rw [PMF.map_comp, mutualInfo_map]
    let fA : ((i : ↥(A.map e.toEmbedding)) → Share i.1) → ((i' : ↥A) → Share (e i'.1)) :=
      fun v i' ↦ v ⟨e i'.1, Finset.mem_map_of_mem e.toEmbedding i'.2⟩
    have hfA : Function.Injective fA := by
      intro v₁ v₂ h
      ext ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact congrFun h ⟨x, hx⟩
    have h2 := entropy_map_eq_of_comp sch.joint
      (F := fun x ↦ (A.map e.toEmbedding).restrict x.2)
      (G := fun x ↦ fA ((A.map e.toEmbedding).restrict x.2)) hfA (fun _ _ ↦ rfl)
    have h3 := entropy_map_eq_of_comp sch.joint
      (F := fun x ↦ (x.1, (A.map e.toEmbedding).restrict x.2))
      (G := fun x ↦ (x.1, fA ((A.map e.toEmbedding).restrict x.2)))
      (Function.injective_id.prodMap hfA) (fun _ _ ↦ rfl)
    change entropy (sch.joint.map Prod.fst) +
        entropy (sch.joint.map fun x ↦ fA ((A.map e.toEmbedding).restrict x.2)) -
        entropy (sch.joint.map fun x ↦ (x.1, fA ((A.map e.toEmbedding).restrict x.2))) = 0
    rw [h2, h3]
    simpa only [mutualInfo_map] using sch.private_unauth (A.map e.toEmbedding) hA

/-- Relabeling parties preserves secret entropy. -/
theorem secretEntropy_relabelParty {Party Party' Secret : Type*}
    {Share : Party → Type*} [Finite Secret] [∀ a, Finite (Share a)]
    {Γ : AccessStructure Party}
    (sch : PerfectScheme Γ Secret Share) (e : Party' ≃ Party) :
    (sch.relabelParty e).secretEntropy = sch.secretEntropy := by
  unfold secretEntropy relabelParty
  rw [PMF.map_comp]
  rfl

/-- Relabeling parties maps `H(Z_{a'})` to `H(Z_{e a'})`. -/
theorem shareEntropy_relabelParty {Party Party' Secret : Type*}
    {Share : Party → Type*} [Finite Secret] [∀ a, Finite (Share a)]
    {Γ : AccessStructure Party}
    (sch : PerfectScheme Γ Secret Share) (e : Party' ≃ Party) (a' : Party') :
    (sch.relabelParty e).shareEntropy a' = sch.shareEntropy (e a') := by
  unfold shareEntropy relabelParty
  rw [PMF.map_comp]
  rfl

/-- Transport a `PerfectScheme` along an equality of access structures. -/
noncomputable def castAccess {Party Secret : Type*} {Share : Party → Type*}
    [Finite Secret] [∀ a, Finite (Share a)] {Γ₁ Γ₂ : AccessStructure Party}
    (h : Γ₁ = Γ₂) (sch : PerfectScheme Γ₁ Secret Share) :
    PerfectScheme Γ₂ Secret Share where
  joint := sch.joint
  secret_entropy_pos := sch.secret_entropy_pos
  correct A hA := sch.correct A (h ▸ hA)
  private_unauth A hA := sch.private_unauth A (h ▸ hA)

theorem secretEntropy_castAccess {Party Secret : Type*} {Share : Party → Type*}
    [Finite Secret] [∀ a, Finite (Share a)] {Γ₁ Γ₂ : AccessStructure Party}
    (h : Γ₁ = Γ₂) (sch : PerfectScheme Γ₁ Secret Share) :
    (sch.castAccess h).secretEntropy = sch.secretEntropy := by
  unfold secretEntropy castAccess
  rfl

theorem shareEntropy_castAccess {Party Secret : Type*} {Share : Party → Type*}
    [Finite Secret] [∀ a, Finite (Share a)] {Γ₁ Γ₂ : AccessStructure Party}
    (h : Γ₁ = Γ₂) (sch : PerfectScheme Γ₁ Secret Share) (a : Party) :
    (sch.castAccess h).shareEntropy a = sch.shareEntropy a := by
  unfold shareEntropy castAccess
  rfl

/-- Relabeling the secret and share alphabets along bijections preserves perfection and all
coalition entropies. -/
noncomputable def mapEquiv {Party Secret Secret' : Type*}
    {Share : Party → Type*} {Share' : Party → Type*}
    [Finite Secret] [∀ a, Finite (Share a)]
    [Finite Secret'] [∀ a, Finite (Share' a)]
    {Γ : AccessStructure Party}
    (sch : PerfectScheme Γ Secret Share)
    (eS : Secret ≃ Secret') (eZ : ∀ a, Share a ≃ Share' a) :
    PerfectScheme Γ Secret' Share' where
  joint := sch.joint.map fun x ↦ (eS x.1, fun a ↦ eZ a (x.2 a))
  secret_entropy_pos := by
    rw [PMF.map_comp]
    have h : entropy (sch.joint.map (Prod.fst ∘ fun x ↦ (eS x.1, fun a ↦ eZ a (x.2 a)))) =
        entropy (sch.joint.map Prod.fst) :=
      entropy_map_eq_of_comp sch.joint (F := Prod.fst) eS.injective (fun _ _ ↦ rfl)
    rw [h]
    exact sch.secret_entropy_pos
  correct A hA := by
    rw [PMF.map_comp, conditionalEntropy, PMF.map_comp]
    let fA : ((i : ↥A) → Share i.1) → ((i : ↥A) → Share' i.1) := fun v i ↦ eZ i.1 (v i)
    have hfA : Function.Injective fA := fun v₁ v₂ h ↦ funext fun i ↦
      (eZ i.1).injective (congrFun h i)
    have h1 := entropy_map_eq_of_comp sch.joint (F := fun x ↦ (A.restrict x.2, x.1))
      (G := (fun x ↦ (A.restrict x.2, x.1)) ∘ fun x ↦ (eS x.1, fun a ↦ eZ a (x.2 a)))
      (e := Prod.map fA eS) (hfA.prodMap eS.injective) (fun _ _ ↦ rfl)
    have h2 := entropy_map_eq_of_comp sch.joint (F := fun x ↦ A.restrict x.2)
      (G := Prod.fst ∘ (fun x ↦ (A.restrict x.2, x.1)) ∘
        fun x ↦ (eS x.1, fun a ↦ eZ a (x.2 a)))
      (e := fA) hfA (fun _ _ ↦ rfl)
    rw [h1, h2]
    simpa only [conditionalEntropy, PMF.map_comp, Function.comp_def] using sch.correct A hA
  private_unauth A hA := by
    rw [PMF.map_comp]
    let fA : ((i : ↥A) → Share i.1) → ((i : ↥A) → Share' i.1) := fun v i ↦ eZ i.1 (v i)
    have hfA : Function.Injective fA := fun v₁ v₂ h ↦ funext fun i ↦
      (eZ i.1).injective (congrFun h i)
    rw [mutualInfo_map]
    have h1 := entropy_map_eq_of_comp sch.joint (F := Prod.fst)
      (G := fun x ↦ eS x.1) eS.injective (fun _ _ ↦ rfl)
    have h2 := entropy_map_eq_of_comp sch.joint (F := fun x ↦ A.restrict x.2)
      (G := fun x ↦ fA (A.restrict x.2)) hfA (fun _ _ ↦ rfl)
    have h3 := entropy_map_eq_of_comp sch.joint (F := fun x ↦ (x.1, A.restrict x.2))
      (G := fun x ↦ (eS x.1, fA (A.restrict x.2))) (eS.injective.prodMap hfA) (fun _ _ ↦ rfl)
    change entropy (sch.joint.map fun x ↦ eS x.1) +
        entropy (sch.joint.map fun x ↦ fA (A.restrict x.2)) -
        entropy (sch.joint.map fun x ↦ (eS x.1, fA (A.restrict x.2))) = 0
    rw [h1, h2, h3]
    simpa only [mutualInfo_map] using sch.private_unauth A hA

end AccessSchemeBridge

end PerfectScheme

section AccessComplexity

universe u v

/-- Every finite monotone access structure with `∅` unauthorized admits a `PerfectScheme` in
arbitrary secret and share universes, constructed from `genericUniformAccessScheme` over `ZMod 2`.
-/
theorem exists_perfectScheme {Party : Type*} [Finite Party]
    (Γ : AccessStructure Party) (hempty : ¬ Γ.authorized ∅) :
    ∃ (Secret : Type u) (Share : Party → Type v)
      (_ : Finite Secret) (_ : ∀ a, Finite (Share a)),
      Nonempty (PerfectScheme Γ Secret Share) := by
  classical
  let := Fintype.ofFinite Party
  let scheme := genericUniformAccessScheme Γ (ZMod 2) hempty
  have hK : uniformOfFintype (GenericKey Γ (ZMod 2)) ∈ scheme.sources :=
    Set.mem_singleton _
  have hpos : 0 < entropy (uniformOfFintype (ZMod 2)) := by
    rw [entropy_uniform, ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hsch₀ : PerfectScheme Γ (ZMod 2) (GenericShare Γ (ZMod 2)) := by
    simpa only [scheme, genericUniformAccessScheme_access] using
      PerfectScheme.ofAccessScheme scheme hK (uniformOfFintype (ZMod 2)) hpos
  let Share' : Party → Type v :=
    fun a ↦ ULift.{v} (Fin (Fintype.card (GenericShare Γ (ZMod 2) a)))
  refine ⟨ULift.{u} (ZMod 2), Share', inferInstance, fun _ ↦ inferInstance,
    ⟨hsch₀.mapEquiv Equiv.ulift.symm
      (fun a ↦ (Fintype.equivFin (GenericShare Γ (ZMod 2) a)).trans Equiv.ulift.symm)⟩⟩

/-- Optimal normalized total share entropy `τ(Γ) = inf_{Π perfect for Γ} τ(Π)` across all finite
perfect secret-sharing schemes for `Γ` in universes `u, v`. -/
noncomputable def totalComplexity {Party : Type*} [Fintype Party]
    (Γ : AccessStructure Party) : ℝ :=
  sInf { r : ℝ | ∃ (Secret : Type u) (Share : Party → Type v)
    (_ : Finite Secret) (_ : ∀ a, Finite (Share a))
    (sch : PerfectScheme Γ Secret Share), sch.normalizedTotalEntropy = r }

/-- Optimal normalized maximum share entropy (information ratio)
`σ(Γ) = inf_{Π perfect for Γ} σ(Π)` across all finite perfect secret-sharing schemes for `Γ`
in universes `u, v`. -/
noncomputable def maxComplexity {Party : Type*} [Fintype Party] [Nonempty Party]
    (Γ : AccessStructure Party) : ℝ :=
  sInf { r : ℝ | ∃ (Secret : Type u) (Share : Party → Type v)
    (_ : Finite Secret) (_ : ∀ a, Finite (Share a))
    (sch : PerfectScheme Γ Secret Share), sch.normalizedMaxEntropy = r }

/-- A uniform lower bound on `τ(Π)` over all perfect schemes for `Γ` yields the same lower bound
on `τ(Γ)` whenever `∅` is unauthorized. -/
theorem le_totalComplexity {Party : Type*} [Fintype Party]
    (Γ : AccessStructure Party) (hempty : ¬ Γ.authorized ∅)
    {c : ℝ}
    (h : ∀ (Secret : Type u) (Share : Party → Type v)
      [Finite Secret] [∀ a, Finite (Share a)]
      (sch : PerfectScheme Γ Secret Share), c ≤ sch.normalizedTotalEntropy) :
    c ≤ totalComplexity.{u, v} Γ := by
  obtain ⟨Secret, Share, hS, hZ, ⟨sch⟩⟩ := exists_perfectScheme.{u, v} Γ hempty
  refine le_csInf ⟨sch.normalizedTotalEntropy, Secret, Share, hS, hZ, sch, rfl⟩ ?_
  rintro r ⟨S', Z', _, _, sch', rfl⟩
  exact h S' Z' sch'

/-- A uniform lower bound on `σ(Π)` over all perfect schemes for `Γ` yields the same lower bound
on `σ(Γ)` whenever `∅` is unauthorized. -/
theorem le_maxComplexity {Party : Type*} [Fintype Party] [Nonempty Party]
    (Γ : AccessStructure Party) (hempty : ¬ Γ.authorized ∅)
    {c : ℝ}
    (h : ∀ (Secret : Type u) (Share : Party → Type v)
      [Finite Secret] [∀ a, Finite (Share a)]
      (sch : PerfectScheme Γ Secret Share), c ≤ sch.normalizedMaxEntropy) :
    c ≤ maxComplexity.{u, v} Γ := by
  obtain ⟨Secret, Share, hS, hZ, ⟨sch⟩⟩ := exists_perfectScheme.{u, v} Γ hempty
  refine le_csInf ⟨sch.normalizedMaxEntropy, Secret, Share, hS, hZ, sch, rfl⟩ ?_
  rintro r ⟨S', Z', _, _, sch', rfl⟩
  exact h S' Z' sch'

end AccessComplexity

end Papers.arxiv_2608_17047
