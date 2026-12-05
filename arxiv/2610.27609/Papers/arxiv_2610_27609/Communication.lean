module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik, Han Mao Kiah,
"Big Secrets Small Shares: Revisiting Secure Multi-Party Computation",
arXiv:2610.27609 (v1), https://arxiv.org/abs/2610.27609.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2610_27609.Security

/-!
# Exact Communication, Amortization, Theorem 1, Linear Scaling, and Witness (Section V.B)

Formalization of Section V.B of Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik, and
Han Mao Kiah, *Big Secrets Small Shares: Revisiting Secure Multi-Party Computation*
(`arXiv:2610.27609v1`, `itw_bsss.tex`, lines 374–394):

- **Protocol-derived message counting**: `nonSelfRecipients`, `card_nonSelfRecipients`,
  `commPreprocBaseElements_eq_sum_msgs`, `commEvalBaseElements_eq_sum_msgs`,
  `commEvalExtElements_eq_sum_msgs`.
- **Exact bit costs (Eq. 13)** & **amortized gate communication (Eq. 14)**:
  `logb_card_adjoinRoot`, `commPreprocBits`, `commEvalBits`, `commEvalBits_eq_sum_gates`,
  `amortizedGateCommBits`, `amortizedGateCommBits_eq_of_full_batches`,
  `amortizedGateCommBits_le_bigO`, `commPreprocBits_le_exact_add_one_batch`,
  `commPreprocBits_sub_exact_lt_one_batch`.
- **Theorem 1 (`main_theorem_1`, `main_theorem_1_perParty`)**: combining full two-phase circuit
  correctness (`fullProtocol_circuit_correct`), full two-phase perfect security
  (`fullProtocol_isPerfectlySimulatable`), exact Eq. (13) and amortized Eq. (14) bit costs
  instantiated at `Real.logb 2 (Fintype.card B)` and `Real.logb 2 (Fintype.card (AdjoinRoot F))`,
  and the one-batch rounding bound.
- **Linear scaling regime (line 393)**: `linearScaling_c_bound`,
  `linearScaling_honest_lower_bound`, `linearScaling_constant_overhead`.
- **Concrete intended-domain non-vacuity witness over `ZMod 11`**: `witnessPolyF`,
  `witnessPolyF_irreducible`, `witnessEvalPoints`, `witnessCircuit`,
  `intendedDomainWitness_zmod11`.
-/

namespace Papers.arxiv_2610_27609

open scoped Polynomial Papers.arxiv_2610_27609

public section

/-! ### 1. Protocol-Derived Message Counting & Exact Communication Costs (Section V.B, Eq. 13) -/

section CommunicationAccounting

/-- Set of non-self recipient parties $[n] \setminus \{p\}$ for any sender $p \in [n]$. -/
def nonSelfRecipients (n : ℕ) (p : Fin n) : Finset (Fin n) :=
  Finset.univ.erase p

lemma card_nonSelfRecipients (n : ℕ) (p : Fin n) : (nonSelfRecipients n p).card = n - 1 := by
  rw [nonSelfRecipients, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
    Fintype.card_fin]

/-- Total base-field ($\mathbb{B}$) elements communicated during $b$ preprocessing batches:
$2n(n-1)b$ (Section V.B, Eq. 13, ). -/
def commPreprocBaseElements (n b : ℕ) : ℕ :=
  2 * n * (n - 1) * b

lemma commPreprocBaseElements_def (n b : ℕ) :
    commPreprocBaseElements n b = 2 * n * (n - 1) * b := by rfl

lemma commPreprocBaseElements_eq_batches (n b : ℕ) :
    commPreprocBaseElements n b = preprocBatchCommElements n * b := by
  rw [commPreprocBaseElements, preprocBatchCommElements_def]

/-- Exact message-set derivation of `commPreprocBaseElements`: in each of $b$ batches, every
dealer $i \in [n]$ sends $2$ base-field shares (one atomic, one compact) to each of the $n - 1$
non-self recipients `nonSelfRecipients n i` (Section IV.B & Section V.B). -/
theorem commPreprocBaseElements_eq_sum_msgs (n b : ℕ) :
    (∑ _r : Fin b, ∑ i : Fin n, 2 * (nonSelfRecipients n i).card) =
      commPreprocBaseElements n b := by
  simp only [card_nonSelfRecipients, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, commPreprocBaseElements]
  ring

/-- Total base-field ($\mathbb{B}$) elements communicated during online circuit evaluation:
$(n - 1)(\ell_I + 6\mathcal{C} + \ell_O)$ (Section V.B, Eq. 13). -/
def commEvalBaseElements (n ℓ_I C ℓ_O : ℕ) : ℕ :=
  (n - 1) * (ℓ_I + 6 * C + ℓ_O)

lemma commEvalBaseElements_def (n ℓ_I C ℓ_O : ℕ) :
    commEvalBaseElements n ℓ_I C ℓ_O = (n - 1) * (ℓ_I + 6 * C + ℓ_O) := by rfl

/-- Exact message-set derivation of `commEvalBaseElements` (Section V.B, line 382):
- each input wire $i \in [\ell_I]$ owned by `owner i` sends $1$ base-field share to each party in
  `nonSelfRecipients n (owner i)` ($n - 1$ elements),
- each multiplication gate $g \in [\mathcal{C}]$ performs $3$ degree-reduction conversions, each
  sending $n - 1$ shares to $P_{\mathsf{king}}$ and returning $n - 1$ shares from
  $P_{\mathsf{king}}$ ($2(n - 1)$ elements per conversion, $6(n - 1)$ per gate),
- each output wire $o \in [\ell_O]$ sends $n - 1$ base-field shares from non-king parties to
  $P_{\mathsf{king}}$. -/
theorem commEvalBaseElements_eq_sum_msgs {n ℓ_I C ℓ_O : ℕ}
    (owner : Fin ℓ_I → Fin n) (king : Fin n) :
    (∑ i : Fin ℓ_I, (nonSelfRecipients n (owner i)).card) +
      (∑ _g : Fin C, 3 * ((nonSelfRecipients n king).card + (nonSelfRecipients n king).card)) +
      (∑ _o : Fin ℓ_O, (nonSelfRecipients n king).card) =
      commEvalBaseElements n ℓ_I C ℓ_O := by
  simp only [card_nonSelfRecipients, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, commEvalBaseElements]
  ring

/-- Total extension-field ($\mathbb{F}$) elements broadcast by $P_{\mathsf{king}}$ during online
output reconstruction: $\ell_O(n - 1)$ (Section V.B, Eq. 13). -/
def commEvalExtElements (n ℓ_O : ℕ) : ℕ :=
  ℓ_O * (n - 1)

lemma commEvalExtElements_def (n ℓ_O : ℕ) :
    commEvalExtElements n ℓ_O = ℓ_O * (n - 1) := by rfl

/-- Exact message-set derivation of `commEvalExtElements`: for each output wire $o \in [\ell_O]$,
$P_{\mathsf{king}}$ broadcasts the reconstructed element in $\mathbb{F}$ to each of the $n - 1$
other parties `nonSelfRecipients n king`. -/
theorem commEvalExtElements_eq_sum_msgs {n ℓ_O : ℕ} (king : Fin n) :
    (∑ _o : Fin ℓ_O, (nonSelfRecipients n king).card) = commEvalExtElements n ℓ_O := by
  simp only [card_nonSelfRecipients, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, commEvalExtElements]

/-- Bit-size identity $\log_2 |\mathbb{F}| = e \log_2 |\mathbb{B}|$ for $\mathbb{F} =
\mathrm{AdjoinRoot}\; F$ over a finite field $\mathbb{B}$ (Section V.B, line 375). -/
theorem logb_card_adjoinRoot {B : Type*} [Field B] [Fintype B] {F : Polynomial B} {e : ℕ}
    [Fintype (AdjoinRoot F)] (hF : F.Monic) (hF_deg : F.natDegree = e) :
    Real.logb 2 (Fintype.card (AdjoinRoot F) : ℝ) =
      (e : ℝ) * Real.logb 2 (Fintype.card B : ℝ) := by
  rw [card_adjoinRoot hF hF_deg, Nat.cast_pow, Real.logb_pow]

/-- For any finite field $B$, $0 < \log_2 |B|$ (since $|B| \ge 2$). -/
theorem logb_card_base_pos {B : Type*} [Field B] [Fintype B] :
    0 < Real.logb 2 (Fintype.card B : ℝ) := by
  have h1 : (1 : ℝ) < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.one_lt_card
  exact Real.logb_pos (by norm_num : (1 : ℝ) < 2) h1

/-- Exact preprocessing communication cost in bits: $B_{\mathrm{pre}} = 2n(n-1)b \log q$
(Section V.B, Eq. 13, ). -/
def commPreprocBits (n b : ℕ) (log_q : ℝ) : ℝ :=
  2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (b : ℝ) * log_q

lemma commPreprocBits_def (n b : ℕ) (log_q : ℝ) :
    commPreprocBits n b log_q = 2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (b : ℝ) * log_q := by rfl

lemma commPreprocBits_eq_elements (n b : ℕ) (log_q : ℝ) :
    commPreprocBits n b log_q = (commPreprocBaseElements n b : ℝ) * log_q := by
  rw [commPreprocBits, commPreprocBaseElements]; push_cast; ring

/-- Exact online circuit evaluation communication cost in bits:
$B_{\mathrm{eval}} = (n-1)(\ell_I + 6\mathcal{C} + \ell_O)\log q + \ell_O(n-1)\log|\mathbb{F}|$
(Section V.B, Eq. 13, ). -/
def commEvalBits (n ℓ_I C ℓ_O : ℕ) (log_q log_F : ℝ) : ℝ :=
  ((n - 1 : ℕ) : ℝ) * ((ℓ_I + 6 * C + ℓ_O : ℕ) : ℝ) * log_q +
    (ℓ_O : ℝ) * ((n - 1 : ℕ) : ℝ) * log_F

lemma commEvalBits_def (n ℓ_I C ℓ_O : ℕ) (log_q log_F : ℝ) :
    commEvalBits n ℓ_I C ℓ_O log_q log_F =
      ((n - 1 : ℕ) : ℝ) * ((ℓ_I + 6 * C + ℓ_O : ℕ) : ℝ) * log_q +
        (ℓ_O : ℝ) * ((n - 1 : ℕ) : ℝ) * log_F := by rfl

lemma commEvalBits_eq_elements (n ℓ_I C ℓ_O : ℕ) (log_q log_F : ℝ) :
    commEvalBits n ℓ_I C ℓ_O log_q log_F =
      (commEvalBaseElements n ℓ_I C ℓ_O : ℝ) * log_q +
        (commEvalExtElements n ℓ_O : ℝ) * log_F := by
  rw [commEvalBits, commEvalBaseElements, commEvalExtElements]; push_cast; ring

/-- Gate-by-gate accounting decomposition of $B_{\mathrm{eval}}$ (Section V.B, line 382). -/
theorem commEvalBits_eq_sum_gates (n ℓ_I C ℓ_O : ℕ) (log_q log_F : ℝ) :
    commEvalBits n ℓ_I C ℓ_O log_q log_F =
      (ℓ_I : ℝ) * (((n - 1 : ℕ) : ℝ) * log_q) +
        (C : ℝ) * (3 * (2 * ((n - 1 : ℕ) : ℝ) * log_q)) +
        (ℓ_O : ℝ) * (((n - 1 : ℕ) : ℝ) * log_q + ((n - 1 : ℕ) : ℝ) * log_F) := by
  rw [commEvalBits]; push_cast; ring

/-- Amortized communication cost per multiplication gate over full preprocessing batches:
$\left(6(n-1) + \frac{6n(n-1)}{n-c}\right)\log q$ (Theorem 1, Eq. 14,
). -/
noncomputable def amortizedGateCommBits (n c : ℕ) (log_q : ℝ) : ℝ :=
  (6 * ((n - 1 : ℕ) : ℝ) + 6 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / ((n - c : ℕ) : ℝ)) * log_q

lemma amortizedGateCommBits_def (n c : ℕ) (log_q : ℝ) :
    amortizedGateCommBits n c log_q =
      (6 * ((n - 1 : ℕ) : ℝ) +
        6 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / ((n - c : ℕ) : ℝ)) * log_q := by rfl

/-- When $3\mathcal{C} = b(n - c)$ (full preprocessing batches, $\mathcal{C} > 0$, $c < n$), the
total preprocessing and online multiplication-gate communication divided by $\mathcal{C}$ equals
`amortizedGateCommBits n c log_q` (Theorem 1, Eq. 14). -/
theorem amortizedGateCommBits_eq_of_full_batches {n c C b : ℕ} (hcn : c < n) (hC : 0 < C)
    (hfull : 3 * C = b * (n - c)) (log_q : ℝ) :
    (commPreprocBits n b log_q + 6 * (C : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q) / (C : ℝ) =
      amortizedGateCommBits n c log_q := by
  have hm_pos : (0 : ℝ) < ((n - c : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hcn
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hfull_real : 3 * (C : ℝ) = (b : ℝ) * ((n - c : ℕ) : ℝ) := by exact_mod_cast hfull
  have hb_eq : (b : ℝ) = 3 * (C : ℝ) / ((n - c : ℕ) : ℝ) := by
    rw [hfull_real, mul_div_cancel_right₀ _ hm_pos.ne']
  rw [commPreprocBits, amortizedGateCommBits, hb_eq]
  have hm_ne : ((n - c : ℕ) : ℝ) ≠ 0 := hm_pos.ne'
  have hC_ne : (C : ℝ) ≠ 0 := hC_pos.ne'
  field_simp [hm_ne, hC_ne]; ring

/-- Explicit upper bound establishing the
$O\!\left(\frac{n^2}{n-c}\frac{\log|\mathbb{F}|}{e}\right)$ asymptotic form in Theorem 1,
Eq. (14). -/
theorem amortizedGateCommBits_le_bigO {n c e : ℕ} (hcn : c < n) (he : 0 < e) {log_q log_F : ℝ}
    (hlog_q : 0 ≤ log_q) (hlog_F : log_F = (e : ℝ) * log_q) :
    amortizedGateCommBits n c log_q ≤
      12 * ((n : ℝ) ^ 2 / ((n - c : ℕ) : ℝ)) * (log_F / (e : ℝ)) := by
  have hm_pos : (0 : ℝ) < ((n - c : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hcn
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hnc_le : ((n - c : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n c
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1_nonneg : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg (n - 1)
  have hlog_eq : log_F / (e : ℝ) = log_q := by rw [hlog_F, mul_div_cancel_left₀ log_q he_pos.ne']
  rw [hlog_eq, amortizedGateCommBits]
  refine mul_le_mul_of_nonneg_right ?_ hlog_q
  have h1 : 6 * ((n - 1 : ℕ) : ℝ) ≤ 6 * (n : ℝ) ^ 2 / ((n - c : ℕ) : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have hmul := mul_le_mul hn1_le hnc_le hm_pos.le hn_nonneg
    nlinarith
  have h2 : 6 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / ((n - c : ℕ) : ℝ) ≤
      6 * (n : ℝ) ^ 2 / ((n - c : ℕ) : ℝ) := div_le_div_of_nonneg_right (by nlinarith) hm_pos.le
  have hsum : 6 * (n : ℝ) ^ 2 / ((n - c : ℕ) : ℝ) + 6 * (n : ℝ) ^ 2 / ((n - c : ℕ) : ℝ) =
      12 * ((n : ℝ) ^ 2 / ((n - c : ℕ) : ℝ)) := by ring
  linarith

/-- Rounding up $b = \lceil 3\mathcal{C} / (n - c) \rceil$ satisfies
$b(n - c) < 3\mathcal{C} + (n - c)$ when $c < n$. -/
theorem numPreprocBatches_mul_lt {C n c : ℕ} (hcn : c < n) :
    numPreprocBatches C n c * (n - c) < 3 * C + (n - c) := by
  rw [numPreprocBatches_def]
  have hm : 0 < n - c := Nat.sub_pos_of_lt hcn
  have hle := Nat.div_mul_le_self (3 * C + (n - c) - 1) (n - c)
  omega

/-- Rounding up $b = \lceil 3\mathcal{C} / (n - c) \rceil$ adds at most one incomplete
preprocessing batch of $2n(n - 1)\log q$ bits over the unrounded preprocessing cost
(Theorem 1, lines 390–391). -/
theorem commPreprocBits_le_exact_add_one_batch {C n c : ℕ} (hcn : c < n) {log_q : ℝ}
    (hlog_q : 0 ≤ log_q) :
    (6 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (C : ℝ) / ((n - c : ℕ) : ℝ)) * log_q ≤
      commPreprocBits n (numPreprocBatches C n c) log_q ∧
    commPreprocBits n (numPreprocBatches C n c) log_q ≤
      (6 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (C : ℝ) / ((n - c : ℕ) : ℝ)) * log_q +
        2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q := by
  have hm_pos : (0 : ℝ) < ((n - c : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hcn
  have hge_real : 3 * (C : ℝ) ≤ (numPreprocBatches C n c : ℝ) * ((n - c : ℕ) : ℝ) := by
    exact_mod_cast three_mul_gates_le_numPreprocBatches_mul (C := C) hcn
  have hle_real :
      (numPreprocBatches C n c : ℝ) * ((n - c : ℕ) : ℝ) ≤ 3 * (C : ℝ) + ((n - c : ℕ) : ℝ) := by
    exact_mod_cast (numPreprocBatches_mul_lt (C := C) hcn).le
  have hb_ge : 3 * (C : ℝ) / ((n - c : ℕ) : ℝ) ≤ (numPreprocBatches C n c : ℝ) :=
    (div_le_iff₀ hm_pos).mpr hge_real
  have hb_le : (numPreprocBatches C n c : ℝ) ≤ 3 * (C : ℝ) / ((n - c : ℕ) : ℝ) + 1 := by
    have hdiv := (le_div_iff₀ hm_pos).mpr hle_real
    rwa [add_div, div_self hm_pos.ne'] at hdiv
  have hfactor_nonneg : 0 ≤ 2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q := by positivity
  rw [commPreprocBits]
  have hrew₁ : (3 * (C : ℝ) / ((n - c : ℕ) : ℝ)) * (2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q) =
      (6 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (C : ℝ) / ((n - c : ℕ) : ℝ)) * log_q := by ring
  have hrew₂ : (numPreprocBatches C n c : ℝ) * (2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q) =
      2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (numPreprocBatches C n c : ℝ) * log_q := by ring
  have hrew₃ : (3 * (C : ℝ) / ((n - c : ℕ) : ℝ) + 1) * (2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q) =
      (6 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (C : ℝ) / ((n - c : ℕ) : ℝ)) * log_q +
        2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q := by ring
  have h1 := mul_le_mul_of_nonneg_right hb_ge hfactor_nonneg
  have h2 := mul_le_mul_of_nonneg_right hb_le hfactor_nonneg
  constructor <;> linarith

/-- Strict one-batch rounding overhead bound when $1 < n$ and $\log q > 0$ (Theorem 1,
lines 390–391). -/
theorem commPreprocBits_sub_exact_lt_one_batch {C n c : ℕ} (hcn : c < n) (hn : 1 < n) {log_q : ℝ}
    (hlog_q : 0 < log_q) :
    commPreprocBits n (numPreprocBatches C n c) log_q -
      (6 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (C : ℝ) / ((n - c : ℕ) : ℝ)) * log_q <
      2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q := by
  have hm_pos : (0 : ℝ) < ((n - c : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hcn
  have hlt_real :
      (numPreprocBatches C n c : ℝ) * ((n - c : ℕ) : ℝ) < 3 * (C : ℝ) + ((n - c : ℕ) : ℝ) := by
    exact_mod_cast numPreprocBatches_mul_lt (C := C) hcn
  have hb_lt : (numPreprocBatches C n c : ℝ) < 3 * (C : ℝ) / ((n - c : ℕ) : ℝ) + 1 := by
    have hdiv := (lt_div_iff₀ hm_pos).mpr hlt_real
    rwa [add_div, div_self hm_pos.ne'] at hdiv
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hfactor_pos : 0 < 2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q := by positivity
  rw [commPreprocBits]
  have hrew₂ : (numPreprocBatches C n c : ℝ) * (2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q) =
      2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (numPreprocBatches C n c : ℝ) * log_q := by ring
  have hrew₃ : (3 * (C : ℝ) / ((n - c : ℕ) : ℝ) + 1) * (2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q) =
      (6 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (C : ℝ) / ((n - c : ℕ) : ℝ)) * log_q +
        2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q := by ring
  have h3 := mul_lt_mul_of_pos_right hb_lt hfactor_pos
  linarith

end CommunicationAccounting

/-! ### 2. Master Theorem 1 (, Section V.B, lines 384–391) -/

section MainTheorem1

/-- **Theorem 1** (, Section V.B, lines 384–391):
Under the parameter regime Eq. (8) ($d = c + 2e - 2$, $D = 2d$, $2c + 4e - 3 \le n < q$), the full
two-phase protocol with $b = \lceil 3\mathcal{C}/(n-c) \rceil$ preprocessing batches:
1. satisfies the field-size bound $n < |\mathbb{B}|$,
2. correctly evaluates any straight-line circuit `ckt` from full preprocessing + online randomness
   (`fullProtocolEvalOutput`),
3. achieves perfect simulation security (`IsPerfectlySimulatableOwned`) against any static
   semi-honest coalition $T \subseteq [n]$ with $|T| \le c$ (possibly including
   $P_{\mathsf{king}}$),
4. has exact communication costs $B_{\mathrm{pre}}, B_{\mathrm{eval}}$ matching Eq. (13) at
   $\log_2 |\mathbb{B}|$ and $\log_2 |\mathbb{F}| = e \log_2 |\mathbb{B}|$,
5. has amortized communication per multiplication gate over full batches equal to
   `amortizedGateCommBits n c (Real.logb 2 |B|) ≤ 12 * (n^2 / (n - c)) * (log₂ |F| / e)` (Eq. 14),
6. has finite-circuit preprocessing cost exceeding the unrounded amortized cost by at most one
   incomplete batch of $2n(n - 1)\log_2|\mathbb{B}|$ bits. -/
theorem main_theorem_1 {B : Type*} [Field B] [Fintype B] {n e c ℓ_I C ℓ_O : ℕ}
    {F : Polynomial B} [Fintype (AdjoinRoot F)]
    (hF : F.Monic) (hF_deg : F.natDegree = e) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hn : 2 * c + 4 * e - 3 ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (owner : Fin ℓ_I → Fin n) :
    let d := atomicDeg c e
    let b := numPreprocBatches C n c
    let hm : 0 < n - c := Nat.sub_pos_of_lt (by omega : c < n)
    let hcap : 3 * C ≤ b * (n - c) := three_mul_gates_le_numPreprocBatches_mul (by omega : c < n)
    let log_q := Real.logb 2 (Fintype.card B : ℝ)
    let log_F := Real.logb 2 (Fintype.card (AdjoinRoot F) : ℝ)
    n < Fintype.card B ∧
    (∀ (tape : FullProtocolTape F e d n b ℓ_I C) (inputs : Fin ℓ_I → AdjoinRoot F) (o : Fin ℓ_O),
      fullProtocolEvalOutput ckt α hm hcap tape inputs o = ckt.evalOutput inputs o) ∧
    IsPerfectlySimulatableOwned c owner (fun x ↦ ckt.evalOutput x)
      (fun T ↦ simulatorFullView (e := e) (d := d) ckt hα_inj hα_ne hm hcap owner T)
      (fun T ↦ realFullProtocolView (e := e) (d := d) ckt α hm hcap owner T) ∧
    log_F = (e : ℝ) * log_q ∧
    commPreprocBits n b log_q =
      ((∑ _r : Fin b, ∑ i : Fin n, 2 * (nonSelfRecipients n i).card : ℕ) : ℝ) * log_q ∧
    (∀ king : Fin n,
      commEvalBits n ℓ_I C ℓ_O log_q log_F =
        (((∑ i : Fin ℓ_I, (nonSelfRecipients n (owner i)).card) +
          (∑ _g : Fin C, 3 * ((nonSelfRecipients n king).card + (nonSelfRecipients n king).card)) +
          (∑ _o : Fin ℓ_O, (nonSelfRecipients n king).card) : ℕ) : ℝ) * log_q +
        ((∑ _o : Fin ℓ_O, (nonSelfRecipients n king).card : ℕ) : ℝ) * log_F) ∧
    (∀ b_full : ℕ, 0 < C → 3 * C = b_full * (n - c) →
      (commPreprocBits n b_full log_q + 6 * (C : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q) / (C : ℝ) =
        amortizedGateCommBits n c log_q) ∧
    amortizedGateCommBits n c log_q ≤
      12 * ((n : ℝ) ^ 2 / ((n - c : ℕ) : ℝ)) * (log_F / (e : ℝ)) ∧
    commPreprocBits n b log_q ≤
      (6 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (C : ℝ) / ((n - c : ℕ) : ℝ)) * log_q +
        2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q := by
  intro d b hm hcap log_q log_F
  have hd : 2 * e - 1 ≤ d := two_mul_sub_one_le_atomicDeg hc
  have h2d : 2 * d + 1 ≤ n := by
    rw [show 2 * d = compactDeg c e from (compactDeg_def c e).symm]
    exact compactDeg_add_one_le_n he hn
  have hthresh : c ≤ d - (2 * e - 1) + 1 := by rw [atomicDeg_privacy_threshold hc he]
  have hcn : c < n := by omega
  have hlogF : log_F = (e : ℝ) * log_q := logb_card_adjoinRoot hF hF_deg
  have hlogq : 0 ≤ log_q := (logb_card_base_pos (B := B)).le
  refine ⟨card_parties_lt_card_base α hα_inj hα_ne,
    fun tape inputs o ↦
      fullProtocol_circuit_correct hF hF_deg he hd h2d hα_inj hm hcap ckt tape inputs o,
    fullProtocol_isPerfectlySimulatable hF hF_deg he hd h2d hthresh hcn hcap hα_inj hα_ne
      ckt owner,
    hlogF,
    by rw [commPreprocBits_eq_elements, commPreprocBaseElements_eq_sum_msgs],
    fun king ↦ by
      rw [commEvalBits_eq_elements, commEvalBaseElements_eq_sum_msgs owner king,
        commEvalExtElements_eq_sum_msgs king],
    fun b_full hC hfull ↦ amortizedGateCommBits_eq_of_full_batches hcn hC hfull log_q,
    amortizedGateCommBits_le_bigO hcn (by omega : 0 < e) hlogq hlogF,
    (commPreprocBits_le_exact_add_one_batch hcn hlogq).2⟩

/-- **Theorem 1 — Per-Party Specialization** ($\ell_I = n$, `owner = id`, matching Section II.A,
Eq. 2 directly via `IsPerfectlySimulatable`). -/
theorem main_theorem_1_perParty {B : Type*} [Field B] [Fintype B] {n e c C ℓ_O : ℕ}
    {F : Polynomial B} [Fintype (AdjoinRoot F)]
    (hF : F.Monic) (hF_deg : F.natDegree = e) (hc : 1 ≤ c) (he : 1 ≤ e)
    (hn : 2 * c + 4 * e - 3 ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (ckt : StraightLineCircuit F n C ℓ_O) :
    let d := atomicDeg c e
    let b := numPreprocBatches C n c
    let hm : 0 < n - c := Nat.sub_pos_of_lt (by omega : c < n)
    let hcap : 3 * C ≤ b * (n - c) := three_mul_gates_le_numPreprocBatches_mul (by omega : c < n)
    let log_q := Real.logb 2 (Fintype.card B : ℝ)
    let log_F := Real.logb 2 (Fintype.card (AdjoinRoot F) : ℝ)
    n < Fintype.card B ∧
    (∀ (tape : FullProtocolTape F e d n b n C) (inputs : Fin n → AdjoinRoot F) (o : Fin ℓ_O),
      fullProtocolEvalOutput ckt α hm hcap tape inputs o = ckt.evalOutput inputs o) ∧
    IsPerfectlySimulatable c (fun x ↦ ckt.evalOutput x)
      (fun T ↦ simulatorFullView (e := e) (d := d) ckt hα_inj hα_ne hm hcap id T)
      (fun T ↦ realFullProtocolView (e := e) (d := d) ckt α hm hcap id T) ∧
    log_F = (e : ℝ) * log_q ∧
    commPreprocBits n b log_q =
      ((∑ _r : Fin b, ∑ i : Fin n, 2 * (nonSelfRecipients n i).card : ℕ) : ℝ) * log_q ∧
    (∀ king : Fin n,
      commEvalBits n n C ℓ_O log_q log_F =
        (((∑ i : Fin n, (nonSelfRecipients n i).card) +
          (∑ _g : Fin C, 3 * ((nonSelfRecipients n king).card + (nonSelfRecipients n king).card)) +
          (∑ _o : Fin ℓ_O, (nonSelfRecipients n king).card) : ℕ) : ℝ) * log_q +
        ((∑ _o : Fin ℓ_O, (nonSelfRecipients n king).card : ℕ) : ℝ) * log_F) ∧
    (∀ b_full : ℕ, 0 < C → 3 * C = b_full * (n - c) →
      (commPreprocBits n b_full log_q + 6 * (C : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q) / (C : ℝ) =
        amortizedGateCommBits n c log_q) ∧
    amortizedGateCommBits n c log_q ≤
      12 * ((n : ℝ) ^ 2 / ((n - c : ℕ) : ℝ)) * (log_F / (e : ℝ)) ∧
    commPreprocBits n b log_q ≤
      (6 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (C : ℝ) / ((n - c : ℕ) : ℝ)) * log_q +
        2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * log_q :=
  main_theorem_1 hF hF_deg hc he hn hα_inj hα_ne ckt id

end MainTheorem1

/-! ### 3. Linear Scaling Regime ($e = \lambda n$, $0 < \lambda < 1/4$, Section V.B, line 393) -/

section LinearScaling

/-- In the linear scaling regime $e = \lambda n$, $2c + 4e - 3 \le n$ yields
$c \le n(1/2 - 2\lambda) + 3/2$ (Section V.B, line 393). -/
theorem linearScaling_c_bound {n c e : ℕ} {lam : ℝ} (hn : 2 * c + 4 * e - 3 ≤ n)
    (hscale : (e : ℝ) = lam * (n : ℝ)) :
    (c : ℝ) ≤ (n : ℝ) * (1 / 2 - 2 * lam) + 3 / 2 := by
  have hreal : 2 * (c : ℝ) + 4 * (e : ℝ) ≤ (n : ℝ) + 3 := by
    exact_mod_cast (by omega : 2 * c + 4 * e ≤ n + 3)
  rw [hscale] at hreal; linarith

/-- In the linear scaling regime $e = \lambda n$ with $2c + 4e - 3 \le n$,
$n - c \ge (1/2 + 2\lambda)n - 3/2$, and for $n \ge 3$, $2\lambda n \le n - c \le n$
(so $n - c = \Theta(n)$; Section V.B, line 393). -/
theorem linearScaling_honest_lower_bound {n c e : ℕ} {lam : ℝ} (he : 1 ≤ e)
    (hn : 2 * c + 4 * e - 3 ≤ n) (hscale : (e : ℝ) = lam * (n : ℝ)) :
    (1 / 2 + 2 * lam) * (n : ℝ) - 3 / 2 ≤ ((n - c : ℕ) : ℝ) ∧
    (3 ≤ n → 2 * lam * (n : ℝ) ≤ ((n - c : ℕ) : ℝ)) ∧
    ((n - c : ℕ) : ℝ) ≤ (n : ℝ) := by
  have hc_bound := linearScaling_c_bound hn hscale
  have hnc_le : ((n - c : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n c
  rw [Nat.cast_sub (by omega : c ≤ n)]
  refine ⟨by linarith, fun hn3 ↦ ?_, by rw [← Nat.cast_sub (by omega : c ≤ n)]; exact hnc_le⟩
  have hn3_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  linarith

/-- In the linear scaling regime $e = \lambda n$ ($0 < \lambda < 1/4$, $n \ge 3$), the amortized
communication per multiplication gate is bounded by $\frac{6}{\lambda^2} \log|\mathbb{F}| =
O(\log|\mathbb{F}|)$ bits (general `log_q`/`log_F` form; Section V.B, line 393). -/
theorem linearScaling_constant_overhead_general {n c e : ℕ} {lam log_q log_F : ℝ} (he : 1 ≤ e)
    (hn : 2 * c + 4 * e - 3 ≤ n) (hn3 : 3 ≤ n) (hlam_pos : 0 < lam)
    (hscale : (e : ℝ) = lam * (n : ℝ)) (hlog_q : 0 ≤ log_q) (hlog_F : log_F = (e : ℝ) * log_q) :
    amortizedGateCommBits n c log_q ≤ (6 / lam ^ 2) * log_F := by
  refine (amortizedGateCommBits_le_bigO (by omega : c < n) (by omega : 0 < e)
    hlog_q hlog_F).trans ?_
  have hnc_ge := (linearScaling_honest_lower_bound he hn hscale).2.1 hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hlogF_nonneg : 0 ≤ log_F := by rw [hlog_F]; positivity
  have hdiv : (n : ℝ) ^ 2 / ((n - c : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / (2 * lam * (n : ℝ)) :=
    div_le_div_of_nonneg_left (sq_nonneg (n : ℝ)) (by positivity) hnc_ge
  have hmul : 12 * ((n : ℝ) ^ 2 / ((n - c : ℕ) : ℝ)) * (log_F / (e : ℝ)) ≤
      12 * ((n : ℝ) ^ 2 / (2 * lam * (n : ℝ))) * (log_F / (e : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlogF_nonneg he_pos.le)
  refine hmul.trans_eq ?_; rw [hscale]
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp [hlam_ne, hn_ne]; ring

/-- Constant amortized overhead relative to plaintext bit-length $\log_2 |\mathbb{F}|$ in the
linear scaling regime $e = \lambda n$ ($0 < \lambda < 1/4$, $n \ge 3$) over any finite field
extension $\mathbb{F} = \mathrm{AdjoinRoot}\; F$ (Section V.B, line 393). -/
theorem linearScaling_constant_overhead {B : Type*} [Field B] [Fintype B] {n c e : ℕ}
    {F : Polynomial B} [Fintype (AdjoinRoot F)] (hF : F.Monic) (hF_deg : F.natDegree = e)
    {lam : ℝ} (he : 1 ≤ e) (hn : 2 * c + 4 * e - 3 ≤ n) (hn3 : 3 ≤ n) (hlam_pos : 0 < lam)
    (hscale : (e : ℝ) = lam * (n : ℝ)) :
    amortizedGateCommBits n c (Real.logb 2 (Fintype.card B : ℝ)) ≤
      (6 / lam ^ 2) * Real.logb 2 (Fintype.card (AdjoinRoot F) : ℝ) :=
  linearScaling_constant_overhead_general he hn hn3 hlam_pos hscale
    (logb_card_base_pos (B := B)).le (logb_card_adjoinRoot hF hF_deg)

end LinearScaling

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness over `ZMod 11` -/

section ConcreteWitnessZMod11

local instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete degree-$2$ polynomial $F(X) = X^2 + 1$ over $\mathbb{F}_{11} = \mathrm{ZMod}\; 11$. -/
noncomputable def witnessPolyF : Polynomial (ZMod 11) :=
  Polynomial.X ^ 2 + Polynomial.C (1 : ZMod 11)

/-- $F(X) = X^2 + 1$ is monic over $\mathrm{ZMod}\; 11$. -/
theorem witnessPolyF_monic : witnessPolyF.Monic := by
  rw [witnessPolyF]
  refine (Polynomial.monic_X_pow 2).add_of_left ?_
  rw [Polynomial.degree_X_pow]; exact Polynomial.degree_C_le.trans_lt (by decide)

/-- $F(X) = X^2 + 1$ has `natDegree` equal to $e = 2$ over $\mathrm{ZMod}\; 11$. -/
theorem witnessPolyF_natDegree : witnessPolyF.natDegree = 2 := by
  rw [witnessPolyF, Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]

/-- Local `Fintype` instance on $\mathbb{F}_{121} = \mathrm{AdjoinRoot}(X^2 + 1)$ over
$\mathrm{ZMod}\; 11$. -/
noncomputable local instance fintypeAdjoinRootWitnessPolyF : Fintype (AdjoinRoot witnessPolyF) :=
  fintypeAdjoinRoot witnessPolyF_monic witnessPolyF_natDegree

/-- $F(X) = X^2 + 1$ has no roots in $\mathrm{ZMod}\; 11$. -/
theorem witnessPolyF_eval_ne_zero (x : ZMod 11) : witnessPolyF.eval x ≠ 0 := by
  have hval : ∀ y : ZMod 11, y ^ 2 + 1 ≠ 0 := by decide
  rw [witnessPolyF, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  exact hval x

/-- $F(X) = X^2 + 1$ is irreducible over $\mathrm{ZMod}\; 11$, so $\mathrm{AdjoinRoot}\; F \cong
\mathbb{F}_{121}$ is a genuine degree-$2$ finite field extension of $\mathbb{F}_{11}$. -/
theorem witnessPolyF_irreducible : Irreducible witnessPolyF := by
  refine ⟨fun hu ↦ by
      have h := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [witnessPolyF_natDegree] at h; omega,
    fun p q hpq ↦ ?_⟩
  by_contra! hnot; rcases hnot with ⟨hp_nu, hq_nu⟩
  have hdeg_pos : ∀ r : Polynomial (ZMod 11), r ≠ 0 → ¬IsUnit r → 1 ≤ r.natDegree := by
    intro r hr0 hru; by_contra hlt
    have hrC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : r.natDegree = 0)
    have hc0 : r.coeff 0 ≠ 0 := fun hc ↦ hr0 (by rw [hrC, hc, map_zero])
    exact hru (hrC ▸ Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hp0 : p ≠ 0 := by rintro rfl; rw [zero_mul] at hpq; exact witnessPolyF_monic.ne_zero hpq
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hpq; exact witnessPolyF_monic.ne_zero hpq
  have hp_deg := hdeg_pos p hp0 hp_nu
  have hq_deg := hdeg_pos q hq0 hq_nu
  have hsum : p.natDegree + q.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, witnessPolyF_natDegree]
  have hp1 : p.natDegree = 1 := by omega
  have hp_lt2 : p.degree < (2 : ℕ) := Polynomial.degree_le_natDegree.trans_lt (by rw [hp1]; decide)
  have hp_eq := (extractLowCoeffs_of_degree_lt hp_lt2).symm.trans (extractLowCoeffs_eq_sum 2 p)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    mul_one, pow_one] at hp_eq
  have hc1 : p.coeff 1 ≠ 0 := by rw [← hp1]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  set x : ZMod 11 := -p.coeff 0 * (p.coeff 1)⁻¹
  have hroot : p.eval x = 0 := by
    conv_lhs => rw [hp_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, x]
    rw [mul_comm (p.coeff 1), mul_assoc, inv_mul_cancel₀ hc1, mul_one, add_neg_cancel]
  exact witnessPolyF_eval_ne_zero x (by rw [hpq, Polynomial.eval_mul, hroot, zero_mul])

/-- Concrete evaluation points $\alpha : \mathrm{Fin}\; 7 \to \mathrm{ZMod}\; 11$ given by
$\alpha(i) = i + 1 \in \{1, \dots, 7\} \subseteq \mathbb{F}_{11} \setminus \{0\}$. -/
def witnessEvalPoints (i : Fin 7) : ZMod 11 :=
  (i.1 + 1 : ZMod 11)

/-- The $7$ evaluation points `witnessEvalPoints` in $\mathrm{ZMod}\; 11$ are distinct. -/
theorem witnessEvalPoints_injective : Function.Injective witnessEvalPoints := by decide

/-- The $7$ evaluation points `witnessEvalPoints` in $\mathrm{ZMod}\; 11$ are all nonzero. -/
theorem witnessEvalPoints_ne_zero (i : Fin 7) : witnessEvalPoints i ≠ 0 := by revert i; decide

/-- Concrete 2-gate straight-line circuit over $\mathbb{F}_{121} = \mathrm{AdjoinRoot}(X^2 + 1)$
with $7$ inputs and $1$ output computing $((x_0 + x_1)(x_2 + x_3)) \cdot (x_4 + x_5 + x_6)$. -/
noncomputable def witnessCircuit : StraightLineCircuit witnessPolyF 7 2 1 where
  gate g :=
    if h0 : g.1 = 0 then
      h0 ▸
        { s := 0
          S := {⟨0, by decide⟩, ⟨1, by decide⟩}
          sCoeff := fun _ ↦ 1
          t := 0
          R := {⟨2, by decide⟩, ⟨3, by decide⟩}
          tCoeff := fun _ ↦ 1 }
    else
      have h1 : g.1 = 1 := by omega
      h1 ▸
        { s := 0
          S := {⟨7, by decide⟩}
          sCoeff := fun _ ↦ 1
          t := 0
          R := {⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
          tCoeff := fun _ ↦ 1 }
  outputWire _ := ⟨8, by decide⟩

/-- **Non-Vacuity Witness for Theorem 1**: all hypotheses of `main_theorem_1` hold simultaneously
on the concrete intended-domain instance over $\mathbb{B} = \mathbb{F}_{11}$ ($q = 11$) with
$F(X) = X^2 + 1$ ($e = 2$, monic and irreducible, $\mathbb{F} = \mathbb{F}_{121}$), $c = 1$,
$n = 7$, $d = 3$, $D = 6$, $2c + 4e - 3 = 7 \le n = 7 < q = 11$, $b = \lceil 6/6 \rceil = 1$
full preprocessing batch, and the concrete 2-gate circuit `witnessCircuit`. -/
theorem intendedDomainWitness_zmod11 :
    let d := atomicDeg 1 2
    let b := numPreprocBatches 2 7 1
    let hm : 0 < 7 - 1 := Nat.sub_pos_of_lt (by decide : 1 < 7)
    let hcap : 3 * 2 ≤ b * (7 - 1) := three_mul_gates_le_numPreprocBatches_mul (by decide : 1 < 7)
    witnessPolyF.Monic ∧ witnessPolyF.natDegree = 2 ∧ Irreducible witnessPolyF ∧
    d = 3 ∧ compactDeg 1 2 = 6 ∧ b = 1 ∧
    2 * 1 + 4 * 2 - 3 ≤ 7 ∧ 7 < Fintype.card (ZMod 11) ∧
    Fintype.card (AdjoinRoot witnessPolyF) = 121 ∧
    Function.Injective witnessEvalPoints ∧ (∀ i : Fin 7, witnessEvalPoints i ≠ 0) ∧
    (∀ (tape : FullProtocolTape witnessPolyF 2 d 7 b 7 2)
        (inputs : Fin 7 → AdjoinRoot witnessPolyF) (o : Fin 1),
      fullProtocolEvalOutput witnessCircuit witnessEvalPoints hm hcap tape inputs o =
        witnessCircuit.evalOutput inputs o) ∧
    IsPerfectlySimulatable 1 (fun x ↦ witnessCircuit.evalOutput x)
      (fun T ↦ simulatorFullView (e := 2) (d := d) witnessCircuit
        witnessEvalPoints_injective witnessEvalPoints_ne_zero hm hcap id T)
      (fun T ↦ realFullProtocolView (e := 2) (d := d) witnessCircuit
        witnessEvalPoints hm hcap id T) ∧
    amortizedGateCommBits 7 1 (Real.logb 2 (Fintype.card (ZMod 11) : ℝ)) ≤
      12 * ((7 : ℝ) ^ 2 / ((7 - 1 : ℕ) : ℝ)) *
        (Real.logb 2 (Fintype.card (AdjoinRoot witnessPolyF) : ℝ) / (2 : ℝ)) := by
  intro d b hm hcap
  obtain ⟨hcard_lt, hcorr, hsec, _, _, _, _, hamort, _⟩ := main_theorem_1_perParty
    witnessPolyF_monic witnessPolyF_natDegree
    (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) (by decide : 2 * 1 + 4 * 2 - 3 ≤ 7)
    witnessEvalPoints_injective witnessEvalPoints_ne_zero witnessCircuit
  have hd3 : d = 3 := by rw [show d = atomicDeg 1 2 from rfl, atomicDeg_def]
  have hD6 : compactDeg 1 2 = 6 := by rw [compactDeg_def, atomicDeg_def]
  have hb1 : b = 1 := by rw [show b = numPreprocBatches 2 7 1 from rfl, numPreprocBatches_def]
  have hcard : Fintype.card (AdjoinRoot witnessPolyF) = 121 := by
    rw [card_adjoinRoot witnessPolyF_monic witnessPolyF_natDegree, ZMod.card]; decide
  refine ⟨witnessPolyF_monic, witnessPolyF_natDegree, witnessPolyF_irreducible,
    hd3, hD6, hb1, by decide, hcard_lt, hcard,
    witnessEvalPoints_injective, witnessEvalPoints_ne_zero,
    hcorr, hsec, hamort⟩

end ConcreteWitnessZMod11

end

end Papers.arxiv_2610_27609
