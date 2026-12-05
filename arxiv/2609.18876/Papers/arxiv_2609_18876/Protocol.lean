module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson, "Low-Rank Masking for Single-Server
Matrix Multiplication", arXiv:2609.18876 (v1), https://arxiv.org/abs/2609.18876v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod

/-!
# Low-Rank Masking Protocol for Single-Server Matrix Multiplication (`arxiv-2609.18876`)

Lean 4 formalization (under standard Lean axioms, without `sorry`) of Section 2.1 (Algorithm 1,
Theorem 1, and Example 1) of Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson,
*Low-Rank Masking for Single-Server Matrix Multiplication* (`arXiv:2609.18876v1`,
https://arxiv.org/abs/2609.18876v1).

## Main declarations

- **Masking scheme and protocol operations**:
  - `Papers.arxiv_2609_18876.LowRankMaskingScheme`: low-rank additive masking factors
    $U \in F^{m \times r}$, $V \in F^{r \times n}$, $Q \in F^{n \times r}$, $W \in F^{r \times p}$.
  - `Papers.arxiv_2609_18876.LowRankMaskingScheme.maskA`,
    `Papers.arxiv_2609_18876.LowRankMaskingScheme.maskB`,
    `Papers.arxiv_2609_18876.LowRankMaskingScheme.maskProd`,
    `Papers.arxiv_2609_18876.LowRankMaskingScheme.maskProd_eq`: masks $R = UV$, $S = QW$, and
    precomputed product $P = U((VQ)W) = RS$.
  - `Papers.arxiv_2609_18876.uploadLeft`, `Papers.arxiv_2609_18876.uploadRight`,
    `Papers.arxiv_2609_18876.serverCompute`, `Papers.arxiv_2609_18876.decode`,
    `Papers.arxiv_2609_18876.protocol_decode_eq_mul`: upload, server multiplication, decoding
    $Z - (AQ)W - U(VB) - P$, and algebraic correctness $AB$.
  - `Papers.arxiv_2609_18876.LowRankMaskingScheme.rank_maskA_le`,
    `Papers.arxiv_2609_18876.LowRankMaskingScheme.rank_maskB_le`: rank bounds
    $\mathrm{rank}(R) \le r$ and $\mathrm{rank}(S) \le r$ over a field.
- **Matrix arithmetic circuits and complexity**:
  - `Papers.arxiv_2609_18876.MatCircuit`, `Papers.arxiv_2609_18876.MatCircuit.eval`,
    `Papers.arxiv_2609_18876.MatCircuit.mulOps`, `Papers.arxiv_2609_18876.MatCircuit.addOps`,
    `Papers.arxiv_2609_18876.MatCircuit.totalOps`,
    `Papers.arxiv_2609_18876.MatCircuit.matMulCount`: straight-line matrix arithmetic circuits
    with exact scalar multiplication, scalar addition/subtraction, total scalar operation, and
    matrix-multiplication counts.
  - `Papers.arxiv_2609_18876.precomputeMaskACircuit`,
    `Papers.arxiv_2609_18876.precomputeMaskBCircuit`,
    `Papers.arxiv_2609_18876.precomputeProdCircuit`,
    `Papers.arxiv_2609_18876.encodeLeftCircuit`,
    `Papers.arxiv_2609_18876.encodeRightCircuit`,
    `Papers.arxiv_2609_18876.serverMultiplyCircuit`,
    `Papers.arxiv_2609_18876.decodeCircuit`, `Papers.arxiv_2609_18876.userTotalMulOps`,
    `Papers.arxiv_2609_18876.userTotalOps`: explicit circuits for Algorithm 1 and user operation
    counts.
- **Main results and witness**:
  -  `Papers.arxiv_2609_18876.protocol_correct_and_complexity`: Theorem 1,
    establishing exact evaluation of all Algorithm 1 circuits, one server matrix multiplication,
    and worst-case user bounds $\le 3(mnr + npr + mpr)$ multiplications and
    $\le 9(mnr + npr + mpr)$ total field operations for $1 \le r \le \min\{m, n, p\}$.
  - `Papers.arxiv_2609_18876.square_protocol_operation_counts`: Example 1,
    establishing exact operation counts for $n \times n$ inputs.
  - `Papers.arxiv_2609_18876.witnessScheme`, `Papers.arxiv_2609_18876.witnessLeft`,
    `Papers.arxiv_2609_18876.witnessRight`,
    `Papers.arxiv_2609_18876.witness_protocol_rank_and_recovery`: intended-domain witness over
    $\mathbb{F}_5$ ($m = n = p = 4$, $r = 2$) with exact rank $2$ masks and exact product recovery
    on non-zero $4 \times 4$ matrices.

## Source correspondence

- Section 2.1 (`\label{alg:outsourcing}`,
  lines 77–101 and 222–224 of `main.tex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_18876

universe u

/-- Low-rank additive masking scheme with factor matrices `U : Matrix (Fin m) (Fin r) F`,
`V : Matrix (Fin r) (Fin n) F`, `Q : Matrix (Fin n) (Fin r) F`, and
`W : Matrix (Fin r) (Fin p) F` over a carrier `F`. -/
@[ext]
structure LowRankMaskingScheme (F : Type u) (m n p r : ℕ) where
  /-- Left factor `U` of the left additive mask `R = U * V`. -/
  U : Matrix (Fin m) (Fin r) F
  /-- Right factor `V` of the left additive mask `R = U * V`. -/
  V : Matrix (Fin r) (Fin n) F
  /-- Left factor `Q` of the right additive mask `S = Q * W`. -/
  Q : Matrix (Fin n) (Fin r) F
  /-- Right factor `W` of the right additive mask `S = Q * W`. -/
  W : Matrix (Fin r) (Fin p) F

namespace LowRankMaskingScheme

variable {F : Type u} {m n p r : ℕ}

/-- Left additive mask `R = s.U * s.V` of dimension `m × n`. -/
def maskA [Mul F] [AddCommMonoid F] (s : LowRankMaskingScheme F m n p r) :
    Matrix (Fin m) (Fin n) F :=
  s.U * s.V

/-- Definitional equation for `maskA`. -/
@[simp, grind =]
lemma maskA_def [Mul F] [AddCommMonoid F] (s : LowRankMaskingScheme F m n p r) :
    s.maskA = s.U * s.V := rfl

/-- Right additive mask `S = s.Q * s.W` of dimension `n × p`. -/
def maskB [Mul F] [AddCommMonoid F] (s : LowRankMaskingScheme F m n p r) :
    Matrix (Fin n) (Fin p) F :=
  s.Q * s.W

/-- Definitional equation for `maskB`. -/
@[simp, grind =]
lemma maskB_def [Mul F] [AddCommMonoid F] (s : LowRankMaskingScheme F m n p r) :
    s.maskB = s.Q * s.W := rfl

/-- Precomputed mask product `P = s.U * ((s.V * s.Q) * s.W)` of dimension `m × p`. -/
def maskProd [Mul F] [AddCommMonoid F] (s : LowRankMaskingScheme F m n p r) :
    Matrix (Fin m) (Fin p) F :=
  s.U * ((s.V * s.Q) * s.W)

/-- Definitional equation for `maskProd`. -/
@[simp, grind =]
lemma maskProd_def [Mul F] [AddCommMonoid F] (s : LowRankMaskingScheme F m n p r) :
    s.maskProd = s.U * ((s.V * s.Q) * s.W) := rfl

/-- Associativity identity showing `s.maskProd = s.maskA * s.maskB` over any semiring. -/
theorem maskProd_eq [Semiring F] (s : LowRankMaskingScheme F m n p r) :
    s.maskProd = s.maskA * s.maskB := by
  simp only [maskProd_def, maskA_def, maskB_def, Matrix.mul_assoc]

end LowRankMaskingScheme

section ProtocolOps

variable {F : Type u} {m n p r : ℕ}

/-- Encoded left upload `X = A + s.maskA` sent by the user to the server. -/
def uploadLeft [Mul F] [AddCommMonoid F] (A : Matrix (Fin m) (Fin n) F)
    (s : LowRankMaskingScheme F m n p r) : Matrix (Fin m) (Fin n) F :=
  A + s.maskA

/-- Definitional equation for `uploadLeft`. -/
@[simp, grind =]
lemma uploadLeft_def [Mul F] [AddCommMonoid F] (A : Matrix (Fin m) (Fin n) F)
    (s : LowRankMaskingScheme F m n p r) :
    uploadLeft A s = A + s.maskA := rfl

/-- Encoded right upload `Y = B + s.maskB` sent by the user to the server. -/
def uploadRight [Mul F] [AddCommMonoid F] (B : Matrix (Fin n) (Fin p) F)
    (s : LowRankMaskingScheme F m n p r) : Matrix (Fin n) (Fin p) F :=
  B + s.maskB

/-- Definitional equation for `uploadRight`. -/
@[simp, grind =]
lemma uploadRight_def [Mul F] [AddCommMonoid F] (B : Matrix (Fin n) (Fin p) F)
    (s : LowRankMaskingScheme F m n p r) :
    uploadRight B s = B + s.maskB := rfl

/-- Server multiplication step `Z = X * Y`. -/
def serverCompute [Mul F] [AddCommMonoid F] (X : Matrix (Fin m) (Fin n) F)
    (Y : Matrix (Fin n) (Fin p) F) : Matrix (Fin m) (Fin p) F :=
  X * Y

/-- Definitional equation for `serverCompute`. -/
@[simp, grind =]
lemma serverCompute_def [Mul F] [AddCommMonoid F] (X : Matrix (Fin m) (Fin n) F)
    (Y : Matrix (Fin n) (Fin p) F) :
    serverCompute X Y = X * Y := rfl

/-- User decoding step `Z - (A * s.Q) * s.W - s.U * (s.V * B) - s.maskProd`. -/
def decode [Ring F] (A : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin n) (Fin p) F)
    (s : LowRankMaskingScheme F m n p r) (Z : Matrix (Fin m) (Fin p) F) :
    Matrix (Fin m) (Fin p) F :=
  Z - (A * s.Q) * s.W - s.U * (s.V * B) - s.maskProd

/-- Definitional equation for `decode`. -/
@[simp, grind =]
lemma decode_def [Ring F] (A : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin n) (Fin p) F)
    (s : LowRankMaskingScheme F m n p r) (Z : Matrix (Fin m) (Fin p) F) :
    decode A B s Z = Z - (A * s.Q) * s.W - s.U * (s.V * B) - s.maskProd := rfl

/-- Exact algebraic recovery of `A * B` from the server product over any ring `F`. -/
theorem protocol_decode_eq_mul [Ring F] (A : Matrix (Fin m) (Fin n) F)
    (B : Matrix (Fin n) (Fin p) F) (s : LowRankMaskingScheme F m n p r) :
    decode A B s (serverCompute (uploadLeft A s) (uploadRight B s)) = A * B := by
  simp only [decode_def, serverCompute_def, uploadLeft_def, uploadRight_def,
    LowRankMaskingScheme.maskA_def, LowRankMaskingScheme.maskB_def,
    LowRankMaskingScheme.maskProd_def]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.mul_assoc]
  abel

/-- Rank upper bound `s.maskA.rank ≤ r` over any field `F`. -/
theorem LowRankMaskingScheme.rank_maskA_le [Field F] (s : LowRankMaskingScheme F m n p r) :
    s.maskA.rank ≤ r := by
  rw [LowRankMaskingScheme.maskA_def]
  exact (Matrix.rank_mul_le_left s.U s.V).trans
    (by simpa using (Matrix.rank_le_card_width s.U))

/-- Rank upper bound `s.maskB.rank ≤ r` over any field `F`. -/
theorem LowRankMaskingScheme.rank_maskB_le [Field F] (s : LowRankMaskingScheme F m n p r) :
    s.maskB.rank ≤ r := by
  rw [LowRankMaskingScheme.maskB_def]
  exact (Matrix.rank_mul_le_left s.Q s.W).trans
    (by simpa using (Matrix.rank_le_card_width s.Q))

end ProtocolOps

/-- Straight-line matrix arithmetic circuit over `F` producing an `a × b` matrix from input
matrices, matrix additions, matrix subtractions, and matrix multiplications. -/
inductive MatCircuit (F : Type u) : ℕ → ℕ → Type u
  /-- Input matrix leaf of size `a × b`. -/
  | input {a b : ℕ} (M : Matrix (Fin a) (Fin b) F) : MatCircuit F a b
  /-- Matrix addition gate on two `a × b` circuits. -/
  | add {a b : ℕ} (c₁ c₂ : MatCircuit F a b) : MatCircuit F a b
  /-- Matrix subtraction gate on two `a × b` circuits. -/
  | sub {a b : ℕ} (c₁ c₂ : MatCircuit F a b) : MatCircuit F a b
  /-- Matrix multiplication gate combining an `a × b` circuit and a `b × c` circuit. -/
  | mul {a b c : ℕ} (c₁ : MatCircuit F a b) (c₂ : MatCircuit F b c) : MatCircuit F a c

namespace MatCircuit

variable {F : Type u}

/-- Evaluates a straight-line matrix arithmetic circuit `c : MatCircuit F a b` to a matrix
over a ring `F`. -/
def eval [Ring F] : {a b : ℕ} → MatCircuit F a b → Matrix (Fin a) (Fin b) F
  | _, _, .input M => M
  | _, _, .add c₁ c₂ => c₁.eval + c₂.eval
  | _, _, .sub c₁ c₂ => c₁.eval - c₂.eval
  | _, _, .mul c₁ c₂ => c₁.eval * c₂.eval

/-- Evaluation of an input leaf. -/
@[simp, grind =]
lemma eval_input [Ring F] {a b : ℕ} (M : Matrix (Fin a) (Fin b) F) :
    (MatCircuit.input M).eval = M := rfl

/-- Evaluation of an addition gate. -/
@[simp, grind =]
lemma eval_add [Ring F] {a b : ℕ} (c₁ c₂ : MatCircuit F a b) :
    (MatCircuit.add c₁ c₂).eval = c₁.eval + c₂.eval := rfl

/-- Evaluation of a subtraction gate. -/
@[simp, grind =]
lemma eval_sub [Ring F] {a b : ℕ} (c₁ c₂ : MatCircuit F a b) :
    (MatCircuit.sub c₁ c₂).eval = c₁.eval - c₂.eval := rfl

/-- Evaluation of a multiplication gate. -/
@[simp, grind =]
lemma eval_mul [Ring F] {a b c : ℕ} (c₁ : MatCircuit F a b) (c₂ : MatCircuit F b c) :
    (MatCircuit.mul c₁ c₂).eval = c₁.eval * c₂.eval := rfl

/-- Number of scalar multiplications performed by a matrix arithmetic circuit `c`. -/
def mulOps : {a b : ℕ} → MatCircuit F a b → ℕ
  | _, _, .input _ => 0
  | _, _, .add c₁ c₂ => c₁.mulOps + c₂.mulOps
  | _, _, .sub c₁ c₂ => c₁.mulOps + c₂.mulOps
  | a, c, @MatCircuit.mul _ _ b _ c₁ c₂ => c₁.mulOps + c₂.mulOps + a * b * c

/-- Scalar multiplication count of an input leaf. -/
@[simp, grind =]
lemma mulOps_input {a b : ℕ} (M : Matrix (Fin a) (Fin b) F) :
    (MatCircuit.input M).mulOps = 0 := rfl

/-- Scalar multiplication count of an addition gate. -/
@[simp, grind =]
lemma mulOps_add {a b : ℕ} (c₁ c₂ : MatCircuit F a b) :
    (MatCircuit.add c₁ c₂).mulOps = c₁.mulOps + c₂.mulOps := rfl

/-- Scalar multiplication count of a subtraction gate. -/
@[simp, grind =]
lemma mulOps_sub {a b : ℕ} (c₁ c₂ : MatCircuit F a b) :
    (MatCircuit.sub c₁ c₂).mulOps = c₁.mulOps + c₂.mulOps := rfl

/-- Scalar multiplication count of a multiplication gate. -/
@[simp, grind =]
lemma mulOps_mul {a b c : ℕ} (c₁ : MatCircuit F a b) (c₂ : MatCircuit F b c) :
    (MatCircuit.mul c₁ c₂).mulOps = c₁.mulOps + c₂.mulOps + a * b * c := rfl

/-- Number of scalar additions and subtractions performed by a matrix arithmetic circuit `c`. -/
def addOps : {a b : ℕ} → MatCircuit F a b → ℕ
  | _, _, .input _ => 0
  | a, b, .add c₁ c₂ => c₁.addOps + c₂.addOps + a * b
  | a, b, .sub c₁ c₂ => c₁.addOps + c₂.addOps + a * b
  | a, c, @MatCircuit.mul _ _ b _ c₁ c₂ => c₁.addOps + c₂.addOps + a * c * (b - 1)

/-- Scalar addition count of an input leaf. -/
@[simp, grind =]
lemma addOps_input {a b : ℕ} (M : Matrix (Fin a) (Fin b) F) :
    (MatCircuit.input M).addOps = 0 := rfl

/-- Scalar addition count of an addition gate. -/
@[simp, grind =]
lemma addOps_add {a b : ℕ} (c₁ c₂ : MatCircuit F a b) :
    (MatCircuit.add c₁ c₂).addOps = c₁.addOps + c₂.addOps + a * b := rfl

/-- Scalar addition count of a subtraction gate. -/
@[simp, grind =]
lemma addOps_sub {a b : ℕ} (c₁ c₂ : MatCircuit F a b) :
    (MatCircuit.sub c₁ c₂).addOps = c₁.addOps + c₂.addOps + a * b := rfl

/-- Scalar addition count of a multiplication gate. -/
@[simp, grind =]
lemma addOps_mul {a b c : ℕ} (c₁ : MatCircuit F a b) (c₂ : MatCircuit F b c) :
    (MatCircuit.mul c₁ c₂).addOps = c₁.addOps + c₂.addOps + a * c * (b - 1) := rfl

/-- Total number of scalar arithmetic operations (`mulOps + addOps`) of a circuit `c`. -/
def totalOps {a b : ℕ} (c : MatCircuit F a b) : ℕ :=
  c.mulOps + c.addOps

/-- Definitional equation for `totalOps`. -/
@[simp, grind =]
lemma totalOps_def {a b : ℕ} (c : MatCircuit F a b) :
    c.totalOps = c.mulOps + c.addOps := rfl

/-- Number of matrix multiplication gates in a circuit `c`. -/
def matMulCount : {a b : ℕ} → MatCircuit F a b → ℕ
  | _, _, .input _ => 0
  | _, _, .add c₁ c₂ => c₁.matMulCount + c₂.matMulCount
  | _, _, .sub c₁ c₂ => c₁.matMulCount + c₂.matMulCount
  | _, _, .mul c₁ c₂ => c₁.matMulCount + c₂.matMulCount + 1

/-- Matrix multiplication gate count of an input leaf. -/
@[simp, grind =]
lemma matMulCount_input {a b : ℕ} (M : Matrix (Fin a) (Fin b) F) :
    (MatCircuit.input M).matMulCount = 0 := rfl

/-- Matrix multiplication gate count of an addition gate. -/
@[simp, grind =]
lemma matMulCount_add {a b : ℕ} (c₁ c₂ : MatCircuit F a b) :
    (MatCircuit.add c₁ c₂).matMulCount = c₁.matMulCount + c₂.matMulCount := rfl

/-- Matrix multiplication gate count of a subtraction gate. -/
@[simp, grind =]
lemma matMulCount_sub {a b : ℕ} (c₁ c₂ : MatCircuit F a b) :
    (MatCircuit.sub c₁ c₂).matMulCount = c₁.matMulCount + c₂.matMulCount := rfl

/-- Matrix multiplication gate count of a multiplication gate. -/
@[simp, grind =]
lemma matMulCount_mul {a b c : ℕ} (c₁ : MatCircuit F a b) (c₂ : MatCircuit F b c) :
    (MatCircuit.mul c₁ c₂).matMulCount = c₁.matMulCount + c₂.matMulCount + 1 := rfl

end MatCircuit

section ProtocolCircuits

variable {F : Type u} {m n p r : ℕ}

/-- Circuit precomputing the left mask `R = s.U * s.V`. -/
def precomputeMaskACircuit (s : LowRankMaskingScheme F m n p r) : MatCircuit F m n :=
  .mul (.input s.U) (.input s.V)

/-- Definitional equation for `precomputeMaskACircuit`. -/
@[simp, grind =]
lemma precomputeMaskACircuit_def (s : LowRankMaskingScheme F m n p r) :
    precomputeMaskACircuit s = .mul (.input s.U) (.input s.V) := rfl

/-- Circuit precomputing the right mask `S = s.Q * s.W`. -/
def precomputeMaskBCircuit (s : LowRankMaskingScheme F m n p r) : MatCircuit F n p :=
  .mul (.input s.Q) (.input s.W)

/-- Definitional equation for `precomputeMaskBCircuit`. -/
@[simp, grind =]
lemma precomputeMaskBCircuit_def (s : LowRankMaskingScheme F m n p r) :
    precomputeMaskBCircuit s = .mul (.input s.Q) (.input s.W) := rfl

/-- Circuit precomputing `P = s.U * ((s.V * s.Q) * s.W)` in optimal parenthesization. -/
def precomputeProdCircuit (s : LowRankMaskingScheme F m n p r) : MatCircuit F m p :=
  .mul (.input s.U) (.mul (.mul (.input s.V) (.input s.Q)) (.input s.W))

/-- Definitional equation for `precomputeProdCircuit`. -/
@[simp, grind =]
lemma precomputeProdCircuit_def (s : LowRankMaskingScheme F m n p r) :
    precomputeProdCircuit s =
      .mul (.input s.U) (.mul (.mul (.input s.V) (.input s.Q)) (.input s.W)) := rfl

/-- Circuit encoding the left upload `X = A + s.maskA` using the precomputed mask `s.maskA`. -/
def encodeLeftCircuit [Mul F] [AddCommMonoid F] (A : Matrix (Fin m) (Fin n) F)
    (s : LowRankMaskingScheme F m n p r) : MatCircuit F m n :=
  .add (.input A) (.input s.maskA)

/-- Definitional equation for `encodeLeftCircuit`. -/
@[simp, grind =]
lemma encodeLeftCircuit_def [Mul F] [AddCommMonoid F] (A : Matrix (Fin m) (Fin n) F)
    (s : LowRankMaskingScheme F m n p r) :
    encodeLeftCircuit A s = .add (.input A) (.input s.maskA) := rfl

/-- Circuit encoding the right upload `Y = B + s.maskB` using the precomputed mask `s.maskB`. -/
def encodeRightCircuit [Mul F] [AddCommMonoid F] (B : Matrix (Fin n) (Fin p) F)
    (s : LowRankMaskingScheme F m n p r) : MatCircuit F n p :=
  .add (.input B) (.input s.maskB)

/-- Definitional equation for `encodeRightCircuit`. -/
@[simp, grind =]
lemma encodeRightCircuit_def [Mul F] [AddCommMonoid F] (B : Matrix (Fin n) (Fin p) F)
    (s : LowRankMaskingScheme F m n p r) :
    encodeRightCircuit B s = .add (.input B) (.input s.maskB) := rfl

/-- Server circuit computing the product `Z = X * Y` of the two uploaded matrices. -/
def serverMultiplyCircuit (X : Matrix (Fin m) (Fin n) F)
    (Y : Matrix (Fin n) (Fin p) F) : MatCircuit F m p :=
  .mul (.input X) (.input Y)

/-- Definitional equation for `serverMultiplyCircuit`. -/
@[simp, grind =]
lemma serverMultiplyCircuit_def (X : Matrix (Fin m) (Fin n) F)
    (Y : Matrix (Fin n) (Fin p) F) :
    serverMultiplyCircuit X Y = .mul (.input X) (.input Y) := rfl

/-- User decoding circuit computing `Z - (A * s.Q) * s.W - s.U * (s.V * B) - s.maskProd`. -/
def decodeCircuit [Mul F] [AddCommMonoid F] (A : Matrix (Fin m) (Fin n) F)
    (B : Matrix (Fin n) (Fin p) F) (s : LowRankMaskingScheme F m n p r)
    (Z : Matrix (Fin m) (Fin p) F) : MatCircuit F m p :=
  .sub
    (.sub
      (.sub (.input Z) (.mul (.mul (.input A) (.input s.Q)) (.input s.W)))
      (.mul (.input s.U) (.mul (.input s.V) (.input B))))
    (.input s.maskProd)

/-- Definitional equation for `decodeCircuit`. -/
@[simp, grind =]
lemma decodeCircuit_def [Mul F] [AddCommMonoid F] (A : Matrix (Fin m) (Fin n) F)
    (B : Matrix (Fin n) (Fin p) F) (s : LowRankMaskingScheme F m n p r)
    (Z : Matrix (Fin m) (Fin p) F) :
    decodeCircuit A B s Z =
      .sub
        (.sub
          (.sub (.input Z) (.mul (.mul (.input A) (.input s.Q)) (.input s.W)))
          (.mul (.input s.U) (.mul (.input s.V) (.input B))))
        (.input s.maskProd) := rfl

/-- Total scalar multiplications executed by the user across precomputation (`R`, `S`, `P`),
encoding (`X`, `Y`), and decoding (`Z - (AQ)W - U(VB) - P`) for dimensions `(m, n, p, r)`. -/
def userTotalMulOps (m n p r : ℕ) : ℕ :=
  let s : LowRankMaskingScheme ℕ m n p r := ⟨0, 0, 0, 0⟩
  (precomputeMaskACircuit s).mulOps + (precomputeMaskBCircuit s).mulOps +
    (precomputeProdCircuit s).mulOps +
    (encodeLeftCircuit (0 : Matrix (Fin m) (Fin n) ℕ) s).mulOps +
    (encodeRightCircuit (0 : Matrix (Fin n) (Fin p) ℕ) s).mulOps +
    (decodeCircuit (0 : Matrix (Fin m) (Fin n) ℕ) (0 : Matrix (Fin n) (Fin p) ℕ) s
      (0 : Matrix (Fin m) (Fin p) ℕ)).mulOps

/-- Definitional equation for `userTotalMulOps`. -/
@[simp, grind =]
lemma userTotalMulOps_def (m n p r : ℕ) :
    userTotalMulOps m n p r =
      m * r * n + n * r * p + (r * n * r + r * r * p + m * r * p) +
        (m * n * r + m * r * p + r * n * p + m * r * p) := by
  unfold userTotalMulOps
  simp [Nat.add_assoc]

/-- Total scalar operations (`mulOps + addOps`) executed by the user across precomputation,
encoding, and decoding for dimensions `(m, n, p, r)`. -/
def userTotalOps (m n p r : ℕ) : ℕ :=
  let s : LowRankMaskingScheme ℕ m n p r := ⟨0, 0, 0, 0⟩
  (precomputeMaskACircuit s).totalOps + (precomputeMaskBCircuit s).totalOps +
    (precomputeProdCircuit s).totalOps +
    (encodeLeftCircuit (0 : Matrix (Fin m) (Fin n) ℕ) s).totalOps +
    (encodeRightCircuit (0 : Matrix (Fin n) (Fin p) ℕ) s).totalOps +
    (decodeCircuit (0 : Matrix (Fin m) (Fin n) ℕ) (0 : Matrix (Fin n) (Fin p) ℕ) s
      (0 : Matrix (Fin m) (Fin p) ℕ)).totalOps

/-- Definitional equation for `userTotalOps`. -/
@[simp, grind =]
lemma userTotalOps_def (m n p r : ℕ) :
    userTotalOps m n p r =
      userTotalMulOps m n p r +
        (m * n * (r - 1) + n * p * (r - 1) +
          (r * r * (n - 1) + r * p * (r - 1) + m * p * (r - 1)) +
          m * n + n * p +
          (m * r * (n - 1) + m * p * (r - 1) + r * p * (n - 1) + m * p * (r - 1) +
            m * p + m * p + m * p)) := by
  unfold userTotalOps userTotalMulOps
  simp only [MatCircuit.totalOps_def, precomputeMaskACircuit_def, precomputeMaskBCircuit_def,
    precomputeProdCircuit_def, encodeLeftCircuit_def, encodeRightCircuit_def, decodeCircuit_def,
    MatCircuit.mulOps_mul, MatCircuit.mulOps_add, MatCircuit.mulOps_sub, MatCircuit.mulOps_input,
    MatCircuit.addOps_mul, MatCircuit.addOps_add, MatCircuit.addOps_sub, MatCircuit.addOps_input]
  ring

private lemma mul_sq_le_left {a b c : ℕ} (h : c ≤ a) : b * c * c ≤ a * b * c := by
  calc
    b * c * c = b * (c * c) := Nat.mul_assoc b c c
    _ ≤ b * (a * c) := Nat.mul_le_mul_left b (Nat.mul_le_mul_right c h)
    _ = a * b * c := by ring

private lemma sq_mul_sub_one_le {a b c : ℕ} (h : c ≤ a) : c * c * (b - 1) ≤ b * a * c := by
  calc
    c * c * (b - 1) ≤ c * c * b := Nat.mul_le_mul_left (c * c) (Nat.sub_le b 1)
    _ = b * (c * c) := by ring
    _ ≤ b * (a * c) := Nat.mul_le_mul_left b (Nat.mul_le_mul_right c h)
    _ = b * a * c := by ring

private lemma mul_le_mul_of_one_le {a b c : ℕ} (hc : 1 ≤ c) : a * b ≤ a * b * c := by
  calc
    a * b = a * b * 1 := (Nat.mul_one (a * b)).symm
    _ ≤ a * b * c := Nat.mul_le_mul_left (a * b) hc

/-- Total scalar multiplications across all user circuits equals `userTotalMulOps m n p r`. -/
theorem user_circuits_mulOps_eq [Mul F] [AddCommMonoid F]
    (A : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin n) (Fin p) F)
    (s : LowRankMaskingScheme F m n p r) (Z : Matrix (Fin m) (Fin p) F) :
    (precomputeMaskACircuit s).mulOps + (precomputeMaskBCircuit s).mulOps +
      (precomputeProdCircuit s).mulOps + (encodeLeftCircuit A s).mulOps +
      (encodeRightCircuit B s).mulOps + (decodeCircuit A B s Z).mulOps =
      userTotalMulOps m n p r := by
  simp only [precomputeMaskACircuit_def, precomputeMaskBCircuit_def, precomputeProdCircuit_def,
    encodeLeftCircuit_def, encodeRightCircuit_def, decodeCircuit_def,
    MatCircuit.mulOps_mul, MatCircuit.mulOps_add, MatCircuit.mulOps_sub, MatCircuit.mulOps_input,
    userTotalMulOps_def]
  ring

/-- Total scalar operations across all user circuits equals `userTotalOps m n p r`. -/
theorem user_circuits_totalOps_eq [Mul F] [AddCommMonoid F]
    (A : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin n) (Fin p) F)
    (s : LowRankMaskingScheme F m n p r) (Z : Matrix (Fin m) (Fin p) F) :
    (precomputeMaskACircuit s).totalOps + (precomputeMaskBCircuit s).totalOps +
      (precomputeProdCircuit s).totalOps + (encodeLeftCircuit A s).totalOps +
      (encodeRightCircuit B s).totalOps + (decodeCircuit A B s Z).totalOps =
      userTotalOps m n p r := by
  simp only [MatCircuit.totalOps_def, precomputeMaskACircuit_def, precomputeMaskBCircuit_def,
    precomputeProdCircuit_def, encodeLeftCircuit_def, encodeRightCircuit_def, decodeCircuit_def,
    MatCircuit.mulOps_mul, MatCircuit.mulOps_add, MatCircuit.mulOps_sub, MatCircuit.mulOps_input,
    MatCircuit.addOps_mul, MatCircuit.addOps_add, MatCircuit.addOps_sub, MatCircuit.addOps_input,
    userTotalOps_def, userTotalMulOps_def]
  ring

/-- Correctness and worst-case arithmetic operation complexity of the low-rank masking
outsourcing protocol: every circuit evaluates to the corresponding
protocol step, the server executes a single matrix multiplication, and for `1 ≤ r ≤ min{m, n, p}`
the user executes at most `3 * (m * n * r + n * p * r + m * p * r)` scalar multiplications and at
most `9 * (m * n * r + n * p * r + m * p * r)` total scalar operations. -/
theorem protocol_correct_and_complexity [Ring F]
    (A : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin n) (Fin p) F)
    (s : LowRankMaskingScheme F m n p r)
    (hr : 1 ≤ r) (hrm : r ≤ m) (hrn : r ≤ n) (hrp : r ≤ p) :
    (precomputeMaskACircuit s).eval = s.maskA ∧
      (precomputeMaskBCircuit s).eval = s.maskB ∧
      (precomputeProdCircuit s).eval = s.maskProd ∧
      (encodeLeftCircuit A s).eval = uploadLeft A s ∧
      (encodeRightCircuit B s).eval = uploadRight B s ∧
      (∀ (X : Matrix (Fin m) (Fin n) F) (Y : Matrix (Fin n) (Fin p) F),
        (serverMultiplyCircuit X Y).eval = serverCompute X Y ∧
          (serverMultiplyCircuit X Y).matMulCount = 1) ∧
      (∀ (Z : Matrix (Fin m) (Fin p) F),
        (decodeCircuit A B s Z).eval = decode A B s Z) ∧
      (decodeCircuit A B s
        (serverMultiplyCircuit (encodeLeftCircuit A s).eval
          (encodeRightCircuit B s).eval).eval).eval = A * B ∧
      userTotalMulOps m n p r ≤ 3 * (m * n * r + n * p * r + m * p * r) ∧
      userTotalOps m n p r ≤ 9 * (m * n * r + n * p * r + m * p * r) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun X Y ↦ ⟨rfl, rfl⟩, fun Z ↦ rfl, ?_, ?_, ?_⟩
  · simp only [decodeCircuit_def, serverMultiplyCircuit_def, encodeLeftCircuit_def,
      encodeRightCircuit_def, MatCircuit.eval_sub, MatCircuit.eval_mul, MatCircuit.eval_add,
      MatCircuit.eval_input]
    simpa [decode_def, serverCompute_def, uploadLeft_def, uploadRight_def] using
      protocol_decode_eq_mul A B s
  · rw [userTotalMulOps_def]
    have h1 : n * r * r ≤ m * n * r := mul_sq_le_left hrm
    have h2 : p * r * r ≤ n * p * r := mul_sq_le_left hrn
    have h_eq :
        m * r * n + n * r * p + (r * n * r + r * r * p + m * r * p) +
          (m * n * r + m * r * p + r * n * p + m * r * p) =
        2 * (m * n * r) + 2 * (n * p * r) + 3 * (m * p * r) + n * r * r + p * r * r := by
      ring
    rw [h_eq]
    omega
  · rw [userTotalOps_def]
    have hmul : userTotalMulOps m n p r ≤ 3 * (m * n * r + n * p * r + m * p * r) := by
      rw [userTotalMulOps_def]
      have h1 : n * r * r ≤ m * n * r := mul_sq_le_left hrm
      have h2 : p * r * r ≤ n * p * r := mul_sq_le_left hrn
      have h_eq :
          m * r * n + n * r * p + (r * n * r + r * r * p + m * r * p) +
            (m * n * r + m * r * p + r * n * p + m * r * p) =
          2 * (m * n * r) + 2 * (n * p * r) + 3 * (m * p * r) + n * r * r + p * r * r := by
        ring
      rw [h_eq]
      omega
    have hr1 : r - 1 ≤ r := Nat.sub_le r 1
    have hn1 : n - 1 ≤ n := Nat.sub_le n 1
    have ha1 : m * n * (r - 1) ≤ m * n * r := Nat.mul_le_mul_left (m * n) hr1
    have ha2 : n * p * (r - 1) ≤ n * p * r := Nat.mul_le_mul_left (n * p) hr1
    have ha3 : r * r * (n - 1) ≤ n * p * r := sq_mul_sub_one_le hrp
    have ha4 : r * p * (r - 1) ≤ n * p * r := by
      calc
        r * p * (r - 1) ≤ r * p * r := Nat.mul_le_mul_left (r * p) hr1
        _ = p * r * r := by ring
        _ ≤ n * p * r := mul_sq_le_left hrn
    have ha5 : m * p * (r - 1) ≤ m * p * r := Nat.mul_le_mul_left (m * p) hr1
    have ha6 : m * n ≤ m * n * r := mul_le_mul_of_one_le hr
    have ha7 : n * p ≤ n * p * r := mul_le_mul_of_one_le hr
    have ha8 : m * r * (n - 1) ≤ m * n * r := by
      calc
        m * r * (n - 1) ≤ m * r * n := Nat.mul_le_mul_left (m * r) hn1
        _ = m * n * r := by ring
    have ha9 : r * p * (n - 1) ≤ n * p * r := by
      calc
        r * p * (n - 1) ≤ r * p * n := Nat.mul_le_mul_left (r * p) hn1
        _ = n * p * r := by ring
    have ha10 : m * p ≤ m * p * r := mul_le_mul_of_one_le hr
    omega

/-- Square matrix (`n × n`) operation counts for Algorithm 1:
decoding takes `4 * n ^ 2 * r` scalar multiplications, encoding takes `2 * n ^ 2` scalar
additions and `0` scalar multiplications, precomputing `R` and `S` takes `2 * n ^ 2 * r` scalar
multiplications, and precomputing `P = U((VQ)W)` takes `n ^ 2 * r + 2 * n * r ^ 2` scalar
multiplications. -/
theorem square_protocol_operation_counts [Semiring F] {n r : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) (s : LowRankMaskingScheme F n n n r)
    (Z : Matrix (Fin n) (Fin n) F) :
    (decodeCircuit A B s Z).mulOps = 4 * n ^ 2 * r ∧
      (encodeLeftCircuit A s).addOps + (encodeRightCircuit B s).addOps = 2 * n ^ 2 ∧
      (encodeLeftCircuit A s).mulOps = 0 ∧
      (encodeRightCircuit B s).mulOps = 0 ∧
      (precomputeMaskACircuit s).mulOps + (precomputeMaskBCircuit s).mulOps = 2 * n ^ 2 * r ∧
      (precomputeProdCircuit s).mulOps = n ^ 2 * r + 2 * n * r ^ 2 := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [decodeCircuit_def, MatCircuit.mulOps_sub, MatCircuit.mulOps_mul,
      MatCircuit.mulOps_input]
    ring
  · simp only [encodeLeftCircuit_def, encodeRightCircuit_def, MatCircuit.addOps_add,
      MatCircuit.addOps_input]
    ring
  · simp only [precomputeMaskACircuit_def, precomputeMaskBCircuit_def, MatCircuit.mulOps_mul,
      MatCircuit.mulOps_input]
    ring
  · simp only [precomputeProdCircuit_def, MatCircuit.mulOps_mul, MatCircuit.mulOps_input]
    ring

end ProtocolCircuits

section Witness

private lemma rank_ge_two_of_topLeft_id {F : Type*} [Field F] (M : Matrix (Fin 4) (Fin 4) F)
    (h00 : M 0 0 = 1) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) (h11 : M 1 1 = 1) :
    2 ≤ M.rank := by
  let colIdx : Fin 2 → Fin 4 := ![0, 1]
  let v : Fin 2 → Fin 4 → F := fun j i ↦ M i (colIdx j)
  have hv_lin : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h0 : (∑ k : Fin 2, g k • v k) 0 = 0 := congr_fun hg 0
    have h1 : (∑ k : Fin 2, g k • v k) 1 = 0 := congr_fun hg 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, v, colIdx,
      Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, h10, h11, mul_one, mul_zero,
      add_zero, zero_add] at h0 h1
    fin_cases j <;> assumption
  have hv_mem : ∀ j : Fin 2, v j ∈ LinearMap.range M.mulVecLin := by
    intro j
    refine ⟨Pi.single (colIdx j) 1, ?_⟩
    ext i
    simp [v, Matrix.mulVec_single]
  let w : Fin 2 → LinearMap.range M.mulVecLin := fun j ↦ ⟨v j, hv_mem j⟩
  have hw_lin : LinearIndependent F w :=
    LinearIndependent.of_comp (LinearMap.range M.mulVecLin).subtype hv_lin
  have hcard := hw_lin.fintype_card_le_finrank
  simpa [Matrix.rank] using hcard

/-- Explicit `4 × 4` rank-`2` masking scheme over `ZMod 5` (`m = n = p = 4`, `r = 2`). -/
def witnessScheme : LowRankMaskingScheme (ZMod 5) 4 4 4 2 where
  U := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, 0 => 1
    | 2, 1 => 1
    | 3, 0 => 1
    | 3, 1 => 2
  V := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 2
    | 0, 3 => 1
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 1
    | 1, 3 => 3
  Q := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, 0 => 2
    | 2, 1 => 1
    | 3, 0 => 3
    | 3, 1 => 4
  W := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 3
    | 0, 3 => 2
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 4
    | 1, 3 => 1

/-- Explicit non-zero `4 × 4` left input matrix over `ZMod 5` for the concrete witness. -/
def witnessLeft : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2
    | 0, 1 => 1
    | 0, 2 => 0
    | 0, 3 => 3
    | 1, 0 => 4
    | 1, 1 => 0
    | 1, 2 => 2
    | 1, 3 => 1
    | 2, 0 => 1
    | 2, 1 => 3
    | 2, 2 => 4
    | 2, 3 => 0
    | 3, 0 => 0
    | 3, 1 => 2
    | 3, 2 => 1
    | 3, 3 => 4

/-- Explicit non-zero `4 × 4` right input matrix over `ZMod 5` for the concrete witness. -/
def witnessRight : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 3
    | 0, 2 => 2
    | 0, 3 => 0
    | 1, 0 => 0
    | 1, 1 => 2
    | 1, 2 => 4
    | 1, 3 => 1
    | 2, 0 => 3
    | 2, 1 => 1
    | 2, 2 => 0
    | 2, 3 => 2
    | 3, 0 => 2
    | 3, 1 => 0
    | 3, 2 => 1
    | 3, 3 => 3

/-- Intended-domain witness over `ZMod 5` (`m = n = p = 4`, `r = 2`) verifying exact rank `2`
for both masks `maskA` and `maskB` and exact product recovery on non-zero `4 × 4` matrices. -/
theorem witness_protocol_rank_and_recovery :
    witnessScheme.maskA.rank = 2 ∧
      witnessScheme.maskB.rank = 2 ∧
      witnessLeft ≠ 0 ∧
      witnessRight ≠ 0 ∧
      witnessLeft * witnessRight ≠ 0 ∧
      (decodeCircuit witnessLeft witnessRight witnessScheme
        (serverMultiplyCircuit (encodeLeftCircuit witnessLeft witnessScheme).eval
          (encodeRightCircuit witnessRight witnessScheme).eval).eval).eval =
        witnessLeft * witnessRight := by
  have hA00 : witnessScheme.maskA 0 0 = 1 := by decide
  have hA01 : witnessScheme.maskA 0 1 = 0 := by decide
  have hA10 : witnessScheme.maskA 1 0 = 0 := by decide
  have hA11 : witnessScheme.maskA 1 1 = 1 := by decide
  have hB00 : witnessScheme.maskB 0 0 = 1 := by decide
  have hB01 : witnessScheme.maskB 0 1 = 0 := by decide
  have hB10 : witnessScheme.maskB 1 0 = 0 := by decide
  have hB11 : witnessScheme.maskB 1 1 = 1 := by decide
  have hL00 : witnessLeft 0 0 ≠ 0 := by decide
  have hR00 : witnessRight 0 0 ≠ 0 := by decide
  have hP00 : (witnessLeft * witnessRight) 0 0 ≠ 0 := by decide
  have hL : witnessLeft ≠ 0 := fun h ↦ hL00 (by simp [h])
  have hR : witnessRight ≠ 0 := fun h ↦ hR00 (by simp [h])
  have hP : witnessLeft * witnessRight ≠ 0 := fun h ↦ hP00 (by simp [h])
  have hPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hRankA : witnessScheme.maskA.rank = 2 :=
    le_antisymm (LowRankMaskingScheme.rank_maskA_le witnessScheme)
      (rank_ge_two_of_topLeft_id witnessScheme.maskA hA00 hA01 hA10 hA11)
  have hRankB : witnessScheme.maskB.rank = 2 :=
    le_antisymm (LowRankMaskingScheme.rank_maskB_le witnessScheme)
      (rank_ge_two_of_topLeft_id witnessScheme.maskB hB00 hB01 hB10 hB11)
  have hMain := protocol_correct_and_complexity witnessLeft witnessRight witnessScheme
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hRankA, hRankB, hL, hR, hP, hMain.2.2.2.2.2.2.2.1⟩

end Witness

end Papers.arxiv_2609_18876
