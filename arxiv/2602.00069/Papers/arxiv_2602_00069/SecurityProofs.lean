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

public import Papers.arxiv_2602_00069.AMD
public import Papers.arxiv_2602_00069.GameHop2
public import Papers.arxiv_2602_00069.QuantumPrivacy
public import Papers.arxiv_2602_00069.RelayProtocol
public import Papers.arxiv_2602_00069.SecretSharing
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Confidentiality and Integrity Security Proofs (`thm:conf`, `thm:relay`, `thm:gamehop`)

Headline security theorems of Robertson, Schaffner, and Verschoor, *Integrity from Algebraic
Manipulation Detection in Trusted-Repeater QKD Networks* (`arXiv:2602.00069`), combining
Lemma 1 (`lem:nQKDsystems`), Lemma 2 (`lem:shift-sss`), Game Hop 1 (`indRelay_hop1_le`,
`forgeRelay_hop1_le`), and Game Hop 2 (`indRelayGameUniform_eq_indSSS`,
`forgeRelayGameUniform_eq_shiftRobustSSS`).

## Main results

* `Papers.arxiv_2602_00069.thm_relay_unqualified`, `Papers.arxiv_2602_00069.thm_relay_le`:
  **Confidentiality** (`thm:conf`, `main.tex:913-921`, and `thm:relay`, `main.tex:1414-1423`):
  `|Pr[Ind-Relay = 1] - 1/2| ≤ n ℓ ε` for all unqualified adaptive quantum adversaries, and
  `Pr[Ind-Relay = 1] ≤ 1/2 + n ℓ ε` for all arbitrary adversaries.
* `Papers.arxiv_2602_00069.thm_relay_counterexample_qualified`: counterexample showing that an
  unrestricted adversary corrupting all paths forces `Pr[Ind-Relay = 1] = 0`, violating
  `|Pr[Ind-Relay = 1] - 1/2| ≤ n ℓ ε` when `n ℓ ε < 1/2`.
* `Papers.arxiv_2602_00069.thm_gamehop`: **Integrity** (`thm:integrity`, `main.tex:1016-1025`,
  and `thm:gamehop`, `main.tex:1624-1634`): `Pr[Forge-Relay = 1] ≤ n ℓ ε + δ` for all adaptive
  quantum adversaries.
* `Papers.arxiv_2602_00069.protocol_confidentiality_and_integrity`: complete end-to-end theorem
  instantiating `alg:protocol` with `(m + 1)`-out-of-`(m + 1)` additive secret sharing and
  Construction 1 (`cdfpwAMDCode d`) via Construction 2 (`robustSSS`), establishing correctness,
  `n ℓ ε`-confidentiality, and `(n ℓ ε + (d + 1) / |F|)`-integrity simultaneously.
* `Papers.arxiv_2602_00069.protocol_3path_zmod5_witness`: concrete non-degenerate witness on the
  3-path, length-2 network (`fig:protocol_simple`) over `ZMod 5` with qubit side information.
-/

public section

namespace Papers.arxiv_2602_00069

open Matrix Finset Cslib Cslib.Crypto Cslib.Quantum Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal NNReal Kronecker ComplexOrder

section MainTheorems

/-- Helper: for any `n` paths each of length `relays i + 1 ≤ ℓ` with `ε`-private QKD links,
`|E| * ε ≤ n * ℓ * ε` holds automatically (without an explicit `0 ≤ ε` binder). -/
private theorem card_edgeIdx_mul_le {n ℓ : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    (relays : Fin n → ℕ) (hlen : ∀ i : Fin n, relays i + 1 ≤ ℓ)
    {ι : EdgeIdx relays → Type} [∀ e, Fintype (ι e)] [∀ e, DecidableEq (ι e)]
    (p : EdgeIdx relays → PMF G)
    (ρ : ∀ e : EdgeIdx relays, G → Matrix (ι e) (ι e) ℂ)
    {ε : ℝ} (hpriv : ∀ e : EdgeIdx relays, IsEpsPrivate (p e) (ρ e) ε) :
    (Fintype.card (EdgeIdx relays) : ℝ) * ε ≤ (n : ℝ) * (ℓ : ℝ) * ε := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let e₀ : EdgeIdx relays := ⟨⟨0, hpos⟩, 0⟩
    have hε0 : 0 ≤ ε := le_trans (traceDistance_nonneg _ _) (hpriv e₀)
    have hle : (Fintype.card (EdgeIdx relays) : ℝ) ≤ (n : ℝ) * (ℓ : ℝ) := by
      exact_mod_cast card_edgeIdx_le relays hlen
    exact mul_le_mul_of_nonneg_right hle hε0

/-- **Confidentiality (collective QKD state version)**: for any collective `εTotal`-private
QKD state `(pQKD, ρQKD)` and perfectly confidential secret-sharing scheme `sss`, every
unqualified adaptive quantum adversary satisfies `|Pr[Ind-Relay = 1] - 1 / 2| ≤ εTotal`. -/
theorem thm_relay_collective_unqualified {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G ι : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
    {sss : SecretSharingScheme n S G} (hconf : sss.IsPerfectlyConfidential)
    (pQKD : PMF (EdgeIdx relays → G))
    {ρQKD : (EdgeIdx relays → G) → Matrix ι ι ℂ}
    (hρ : ∀ q, IsDensityMatrix (ρQKD q))
    {εTotal : ℝ} (hpriv : IsEpsPrivate pQKD ρQKD εTotal)
    (adv : IndRelayAdv relays S G ι) (hunq : adv.IsUnqualified sss.access) :
    |indRelayWinProb sss pQKD ρQKD adv - 1 / 2| ≤ εTotal := by
  let ρE := reducedQuantumState pQKD ρQKD
  let hρE := isDensityMatrix_reducedQuantumState pQKD hρ
  have hhop1 := indRelay_hop1_le sss pQKD hρ adv
  have hhop2 := indRelayGameUniform_eq_indSSS sss (adv.toClassical ρE hρE)
  have hunqB := indReduction_isUnqualified sss (adv.toClassical_isUnqualified hunq ρE hρE)
  have hhalf :
      ((indRelayGameUniform sss (adv.toClassical ρE hρE)).succProbability : ℝ) = 1 / 2 := by
    rw [hhop2]
    exact indSSS_succProbability_eq_half_of_unqualified hconf _ hunqB
  dsimp only at hhop1
  rw [hhalf] at hhop1
  exact le_trans hhop1 hpriv

/-- **Confidentiality — Theorems 1 & 2 (`thm:conf`, `main.tex:913-921`; `thm:relay`,
`main.tex:1414-1423`)**: in a trusted-repeater network with `n` disjoint paths of length at most
`ℓ`, independent `ε`-private QKD links (`def:statprivacyqsideinfo`), and a perfectly confidential
secret-sharing scheme, every unqualified adaptive quantum adversary satisfies
`|Pr[Ind-Relay(Π_r, A) = 1] - 1 / 2| ≤ n * ℓ * ε`. -/
theorem thm_relay_unqualified {n ℓ : ℕ} (relays : Fin n → ℕ)
    (hlen : ∀ i : Fin n, relays i + 1 ≤ ℓ)
    {S : Type*} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {ι : EdgeIdx relays → Type} [∀ e, Fintype (ι e)] [∀ e, DecidableEq (ι e)]
    {sss : SecretSharingScheme n S G} (hconf : sss.IsPerfectlyConfidential)
    (p : EdgeIdx relays → PMF G)
    (ρ : ∀ e : EdgeIdx relays, G → Matrix (ι e) (ι e) ℂ)
    (hρ : ∀ e g, IsDensityMatrix (ρ e g))
    {ε : ℝ} (hpriv : ∀ e : EdgeIdx relays, IsEpsPrivate (p e) (ρ e) ε)
    (adv : IndRelayAdv relays S G (∀ e : EdgeIdx relays, ι e))
    (hunq : adv.IsUnqualified sss.access) :
    |indRelayWinProb sss (Cslib.Probability.PMF.pi p) (jointLinkState ρ) adv - 1 / 2| ≤
      (n : ℝ) * (ℓ : ℝ) * ε := by
  have hcoll := lem_nQKDsystems_fintype p ρ hρ hpriv
  have hmain := thm_relay_collective_unqualified hconf (Cslib.Probability.PMF.pi p)
    (isDensityMatrix_jointLinkState ρ hρ) hcoll adv hunq
  exact le_trans hmain (card_edgeIdx_mul_le relays hlen p ρ hpriv)

/-- **One-sided Confidentiality for ALL adversaries**: dropping the unqualified restriction on `A`,
every adaptive quantum adversary (even one that may corrupt a qualified set of paths) satisfies
`Pr[Ind-Relay(Π_r, A) = 1] ≤ 1 / 2 + n * ℓ * ε`. -/
theorem thm_relay_le {n ℓ : ℕ} (relays : Fin n → ℕ)
    (hlen : ∀ i : Fin n, relays i + 1 ≤ ℓ)
    {S : Type*} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {ι : EdgeIdx relays → Type} [∀ e, Fintype (ι e)] [∀ e, DecidableEq (ι e)]
    {sss : SecretSharingScheme n S G} (hconf : sss.IsPerfectlyConfidential)
    (p : EdgeIdx relays → PMF G)
    (ρ : ∀ e : EdgeIdx relays, G → Matrix (ι e) (ι e) ℂ)
    (hρ : ∀ e g, IsDensityMatrix (ρ e g))
    {ε : ℝ} (hpriv : ∀ e : EdgeIdx relays, IsEpsPrivate (p e) (ρ e) ε)
    (adv : IndRelayAdv relays S G (∀ e : EdgeIdx relays, ι e)) :
    indRelayWinProb sss (Cslib.Probability.PMF.pi p) (jointLinkState ρ) adv ≤
      1 / 2 + (n : ℝ) * (ℓ : ℝ) * ε := by
  let pQKD := Cslib.Probability.PMF.pi p
  let ρQKD := jointLinkState ρ
  let ρE := reducedQuantumState pQKD ρQKD
  let hρE := isDensityMatrix_reducedQuantumState pQKD (isDensityMatrix_jointLinkState ρ hρ)
  have hhop1 := indRelay_hop1_le sss pQKD (isDensityMatrix_jointLinkState ρ hρ) adv
  have hhop2 := indRelayGameUniform_eq_indSSS sss (adv.toClassical ρE hρE)
  have hle_half :
      ((indRelayGameUniform sss (adv.toClassical ρE hρE)).succProbability : ℝ) ≤ 1 / 2 := by
    rw [hhop2]
    exact indSSS_succProbability_le_half hconf _
  have hcoll := lem_nQKDsystems_fintype p ρ hρ hpriv
  have hcard := card_edgeIdx_mul_le relays hlen p ρ hpriv
  have habs : indRelayWinProb sss pQKD ρQKD adv -
      ((indRelayGameUniform sss (adv.toClassical ρE hρE)).succProbability : ℝ) ≤
      (n : ℝ) * (ℓ : ℝ) * ε :=
    le_trans (le_abs_self _) (le_trans hhop1 (le_trans hcoll hcard))
  linarith

/-- Helper quantum adversary corrupting node `(j, 0)` on every path `j < k` (for `relays = 1`). -/
private def corruptAllPathsAdv (m : ℕ) (G : Type) :
    (k : ℕ) → k ≤ m + 1 →
      QuantumOracleAdv (relayResp (fun _ : Fin (m + 1) ↦ 1) G)
        (∀ _ : EdgeIdx (fun _ : Fin (m + 1) ↦ 1), Fin 2) Bool
  | 0, _ => .pure true
  | k + 1, hk =>
    .query (.corrupt ⟨k, hk⟩ 0) fun _ ↦ corruptAllPathsAdv m G k (Nat.le_of_succ_le hk)

/-- **Counterexample to dropping the unqualified-adversary condition in `thm:relay`
(`main.tex:1419`)**: on a network with `m + 1` paths of length `ℓ = 2` (1 intermediate repeater per
path), perfectly uniform `0`-private QKD keys over any finite group `G`, and
`(m + 1)`-out-of-`(m + 1)` additive secret sharing, corrupting the intermediate repeater on every
path forces `T = Finset.univ` (qualified) and therefore `Pr[Ind-Relay = 1] = 0`, yielding
`|0 - 1/2| = 1/2 > (m + 1) * 2 * 0`. -/
theorem thm_relay_counterexample_qualified (m : ℕ) (G : Type)
    [AddCommGroup G] [Fintype G] [DecidableEq G] :
    let relays : Fin (m + 1) → ℕ := fun _ ↦ 1
    let p : EdgeIdx relays → PMF G := fun _ ↦ Cslib.Probability.PMF.uniformOfFintype G
    let σ : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let ρ : ∀ _ : EdgeIdx relays, G → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ σ
    (∀ e g, IsDensityMatrix (ρ e g)) ∧
    (∀ e, IsEpsPrivate (p e) (ρ e) 0) ∧
    ∃ adv : IndRelayAdv relays G G (∀ _ : EdgeIdx relays, Fin 2),
      indRelayWinProb (additiveSSS m G) (Cslib.Probability.PMF.pi p) (jointLinkState ρ) adv = 0 ∧
      |indRelayWinProb (additiveSSS m G) (Cslib.Probability.PMF.pi p) (jointLinkState ρ) adv -
        1 / 2| > ((m + 1 : ℕ) : ℝ) * (2 : ℕ) * 0 := by
  classical
  intro relays p σ ρ
  have hσ : IsDensityMatrix σ := by
    refine ⟨?_, ?_⟩
    · have hpos : (0 : ℂ) ≤ ((2 : ℝ)⁻¹ : ℂ) := by
        rw [← Complex.ofReal_inv]
        exact Complex.zero_le_real.mpr (by norm_num)
      exact Matrix.PosSemidef.one.smul hpos
    · simp [σ, Matrix.trace]
  have hpriv : ∀ e, IsEpsPrivate (p e) (ρ e) 0 := fun _ ↦ isEpsPrivate_uniform_const G σ
  have hzero_eff :
      ∀ (k : ℕ) (hk : k ≤ m + 1) (q : EdgeIdx relays → G) (b : Bool) (st : RelayState relays),
        st.relayed = ∅ →
        (∀ j : Fin (m + 1), k ≤ j.val → j ∈ st.corrupted) →
        (corruptAllPathsAdv m G k hk).winEffect (relayStepFn q)
          (fun ⟨b', st'⟩ ↦ indWinCond (additiveSSS m G).access b b' st'.corrupted)
          st = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ q b st _ hcov
      simp only [corruptAllPathsAdv, QuantumOracleAdv.winEffect_pure]
      have hall : (additiveSSS m G).access.authorized st.corrupted := by
        rw [additiveSSS_access, additiveAccessStructure_authorized_iff, Finset.eq_univ_iff_forall]
        exact fun j ↦ hcov j (Nat.zero_le _)
      simp [indWinCond_eq_false_of_authorized _ _ hall]
    | succ k ih =>
      intro hk q b st hrel hcov
      simp only [corruptAllPathsAdv, QuantumOracleAdv.winEffect_query, relayStepFn_corrupt]
      have hnot : (⟨⟨k, hk⟩, 0⟩ : NodeIdx relays) ∉ st.relayed := by
        rw [hrel]; exact Finset.notMem_empty _
      simp only [hnot, ↓reduceIte]
      refine ih (Nat.le_of_succ_le hk) q b _ hrel fun j hj ↦ ?_
      by_cases hjk : j.val = k
      · have hjEq : j = ⟨k, hk⟩ := Fin.ext hjk
        rw [hjEq]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hcov j (by omega))
  let adv : IndRelayAdv relays G G (∀ _ : EdgeIdx relays, Fin 2) :=
    ⟨Unit, PMF.pure (0, 0, ()), fun _ _ ↦ corruptAllPathsAdv m G (m + 1) le_rfl⟩
  have hwin : indRelayWinProb (additiveSSS m G) (Cslib.Probability.PMF.pi p)
      (jointLinkState ρ) adv = 0 :=
    indRelayWinProb_eq_zero_of_winEffect_eq_zero _ _ _ adv fun b _ _ q ↦
      hzero_eff (m + 1) le_rfl q b (RelayState.empty relays) rfl
        (fun j hj ↦ absurd hj (not_le.mpr j.isLt))
  refine ⟨fun _ _ ↦ hσ, hpriv, adv, hwin, ?_⟩
  rw [hwin]
  norm_num

/-- **Integrity (collective QKD state version)**: for any collective `εTotal`-private QKD state
`(pQKD, ρQKD)` and `δ`-shift-robust secret-sharing scheme `sss`, every adaptive quantum adversary
satisfies `Pr[Forge-Relay = 1] ≤ εTotal + δ`. -/
theorem thm_gamehop_collective {n : ℕ} {relays : Fin n → ℕ} {S : Type*} {G ι : Type}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
    {sss : SecretSharingScheme n S G} {δ : ℝ} (hrob : sss.IsDeltaShiftRobust δ)
    (pQKD : PMF (EdgeIdx relays → G))
    {ρQKD : (EdgeIdx relays → G) → Matrix ι ι ℂ}
    (hρ : ∀ q, IsDensityMatrix (ρQKD q))
    {εTotal : ℝ} (hpriv : IsEpsPrivate pQKD ρQKD εTotal)
    (adv : ForgeRelayAdv relays S G ι) :
    forgeRelayWinProb sss pQKD ρQKD adv ≤ εTotal + δ := by
  let ρE := reducedQuantumState pQKD ρQKD
  let hρE := isDensityMatrix_reducedQuantumState pQKD hρ
  have hhop1 := forgeRelay_hop1_le sss pQKD hρ adv
  have hhop2 := forgeRelayGameUniform_eq_shiftRobustSSS sss (adv.toClassical ρE hρE)
  have hrobB : ((forgeRelayGameUniform sss (adv.toClassical ρE hρE)).succProbability : ℝ) ≤ δ := by
    rw [hhop2]
    exact hrob (integrityReduction (adv.toClassical ρE hρE))
  have habs : forgeRelayWinProb sss pQKD ρQKD adv -
      ((forgeRelayGameUniform sss (adv.toClassical ρE hρE)).succProbability : ℝ) ≤ εTotal :=
    le_trans (le_abs_self _) (le_trans hhop1 hpriv)
  linarith

/-- **Integrity — Theorems 3 & 4 (`thm:integrity`, `main.tex:1016-1025`; `thm:gamehop`,
`main.tex:1624-1634`)**: in a trusted-repeater network with `n` disjoint paths of length at most
`ℓ`, independent `ε`-private QKD links (`def:statprivacyqsideinfo`), and a `δ`-shift-robust
secret-sharing scheme, every adaptive quantum adversary satisfies
`Pr[Forge-Relay(Π_r, A) = 1] ≤ n * ℓ * ε + δ`. -/
theorem thm_gamehop {n ℓ : ℕ} (relays : Fin n → ℕ)
    (hlen : ∀ i : Fin n, relays i + 1 ≤ ℓ)
    {S : Type*} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {ι : EdgeIdx relays → Type} [∀ e, Fintype (ι e)] [∀ e, DecidableEq (ι e)]
    {sss : SecretSharingScheme n S G} {δ : ℝ} (hrob : sss.IsDeltaShiftRobust δ)
    (p : EdgeIdx relays → PMF G)
    (ρ : ∀ e : EdgeIdx relays, G → Matrix (ι e) (ι e) ℂ)
    (hρ : ∀ e g, IsDensityMatrix (ρ e g))
    {ε : ℝ} (hpriv : ∀ e : EdgeIdx relays, IsEpsPrivate (p e) (ρ e) ε)
    (adv : ForgeRelayAdv relays S G (∀ e : EdgeIdx relays, ι e)) :
    forgeRelayWinProb sss (Cslib.Probability.PMF.pi p) (jointLinkState ρ) adv ≤
      (n : ℝ) * (ℓ : ℝ) * ε + δ := by
  have hcoll := lem_nQKDsystems_fintype p ρ hρ hpriv
  have hmain := thm_gamehop_collective hrob (Cslib.Probability.PMF.pi p)
    (isDensityMatrix_jointLinkState ρ hρ) hcoll adv
  linarith [card_edgeIdx_mul_le relays hlen p ρ hpriv]

/-- **Complete End-to-End Instantiation of `alg:protocol` (`const:encode` + `constr:robust-share` +
`alg:protocol`)**: instantiating the multipath relaying protocol over a network of `m + 1` disjoint
paths of length at most `ℓ` with `(m + 1)`-out-of-`(m + 1)` additive secret sharing and the
CDFPW polynomial AMD code over a finite field `F` with `((d + 2 : ℕ) : F) ≠ 0` simultaneously
achieves:
1. **Correctness**: honest forwarding recovers `s` for every supported share vector;
2. **`(m + 1) * ℓ * ε`-Confidentiality**: against every unqualified adaptive quantum adversary;
3. **`((m + 1) * ℓ * ε + (d + 1) / |F|)`-Integrity**: against every adaptive quantum adversary. -/
theorem protocol_confidentiality_and_integrity {m ℓ d : ℕ} {F : Type}
    [Field F] [Fintype F] [DecidableEq F] (hd : ((d + 2 : ℕ) : F) ≠ 0)
    (relays : Fin (m + 1) → ℕ) (hlen : ∀ i : Fin (m + 1), relays i + 1 ≤ ℓ)
    {ι : EdgeIdx relays → Type} [∀ e, Fintype (ι e)] [∀ e, DecidableEq (ι e)]
    (p : EdgeIdx relays → PMF ((Fin d → F) × F × F))
    (ρ : ∀ e : EdgeIdx relays, (Fin d → F) × F × F → Matrix (ι e) (ι e) ℂ)
    (hρ : ∀ e g, IsDensityMatrix (ρ e g))
    {ε : ℝ} (hpriv : ∀ e : EdgeIdx relays, IsEpsPrivate (p e) (ρ e) ε) :
    let sss := robustSSS (additiveSSS m ((Fin d → F) × F × F)) (cdfpwAMDCode (F := F) d)
    (∀ (q : EdgeIdx relays → (Fin d → F) × F × F) (s : Fin d → F)
        {vec : Fin (m + 1) → (Fin d → F) × F × F}, vec ∈ (sss.share s).support →
        sss.recover (bobDecrypt q fun i ↦
          some (honestPathCiphertext q vec i (Fin.last (relays i)))) = some s) ∧
    (∀ adv : IndRelayAdv relays (Fin d → F) ((Fin d → F) × F × F) (∀ e : EdgeIdx relays, ι e),
        adv.IsUnqualified sss.access →
        |indRelayWinProb sss (Cslib.Probability.PMF.pi p) (jointLinkState ρ) adv - 1 / 2| ≤
          ((m + 1 : ℕ) : ℝ) * (ℓ : ℝ) * ε) ∧
    (∀ adv : ForgeRelayAdv relays (Fin d → F) ((Fin d → F) × F × F) (∀ e : EdgeIdx relays, ι e),
        forgeRelayWinProb sss (Cslib.Probability.PMF.pi p) (jointLinkState ρ) adv ≤
          ((m + 1 : ℕ) : ℝ) * (ℓ : ℝ) * ε + ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) := by
  intro sss
  have hconf : sss.IsPerfectlyConfidential :=
    robustSSS_isPerfectlyConfidential (additiveSSS_isPerfectlyConfidential m _) _
  have hrob : sss.IsDeltaShiftRobust (((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) :=
    lem_shift_sss (additiveSSS_isPerfectlyConfidential m _) (additiveSSS_isLinear m _)
      (by simpa only [Nat.cast_add, Nat.cast_one] using cdfpwAMDCode_isDeltaAMD hd)
  refine ⟨?_, ?_, ?_⟩
  · intro q s vec hvec
    exact protocol_correct sss (by simp [sss, robustSSS_access, additiveSSS_access]) q s hvec
  · intro adv hunq
    exact thm_relay_unqualified relays hlen hconf p ρ hρ hpriv adv hunq
  · intro adv
    exact thm_gamehop relays hlen hrob p ρ hρ hpriv adv

/-- **Non-degenerate intended-domain joint witness (`fig:protocol_simple`)**: on the 3-path,
length-2 trusted-repeater network (`n = 3`, `ℓ = 2`, 6 QKD links, 3 repeaters) with `F = ZMod 5`,
`d = 1` (`|S| = 5`, `|G| = 125`, `δ = 2 / 5`) and qubit side-information registers `ι _ = Fin 2`,
all hypotheses of `protocol_confidentiality_and_integrity` are jointly satisfied. -/
theorem protocol_3path_zmod5_witness :
    let relays : Fin 3 → ℕ := fun _ ↦ 1
    let G := (Fin 1 → ZMod 5) × ZMod 5 × ZMod 5
    let sss := robustSSS (additiveSSS 2 G) (cdfpwAMDCode (F := ZMod 5) 1)
    let p : EdgeIdx relays → PMF G := fun _ ↦ Cslib.Probability.PMF.uniformOfFintype G
    let σ : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let ρ : ∀ _ : EdgeIdx relays, G → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ σ
    (∀ adv : IndRelayAdv relays (Fin 1 → ZMod 5) G (∀ _ : EdgeIdx relays, Fin 2),
        adv.IsUnqualified sss.access →
        |indRelayWinProb sss (Cslib.Probability.PMF.pi p) (jointLinkState ρ) adv - 1 / 2| = 0) ∧
    (∀ adv : ForgeRelayAdv relays (Fin 1 → ZMod 5) G (∀ _ : EdgeIdx relays, Fin 2),
        forgeRelayWinProb sss (Cslib.Probability.PMF.pi p) (jointLinkState ρ) adv ≤ 2 / 5) := by
  have hd_raw : ((1 + 2 : ℕ) : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro relays G sss p σ ρ
  have hσ : IsDensityMatrix σ := by
    refine ⟨?_, ?_⟩
    · have hpos : (0 : ℂ) ≤ ((2 : ℝ)⁻¹ : ℂ) := by
        rw [← Complex.ofReal_inv]
        exact Complex.zero_le_real.mpr (by norm_num)
      exact Matrix.PosSemidef.one.smul hpos
    · simp [σ, Matrix.trace]
  have hpriv : ∀ e, IsEpsPrivate (p e) (ρ e) 0 := fun _ ↦ isEpsPrivate_uniform_const G σ
  have hmain := protocol_confidentiality_and_integrity (m := 2) (ℓ := 2) (d := 1) (F := ZMod 5)
    hd_raw relays (fun _ ↦ le_rfl) p ρ (fun _ _ ↦ hσ) hpriv
  refine ⟨fun adv hunq ↦ ?_, fun adv ↦ ?_⟩
  · have h := hmain.2.1 adv hunq
    have hle :
        |indRelayWinProb sss (Cslib.Probability.PMF.pi p) (jointLinkState ρ) adv - 1 / 2| ≤ 0 := by
      simpa using h
    exact le_antisymm hle (abs_nonneg _)
  · have h := hmain.2.2 adv
    have hcard : (Fintype.card (ZMod 5) : ℝ) = 5 := by simp
    rw [hcard] at h
    norm_num at h
    exact h

end MainTheorems

end Papers.arxiv_2602_00069
