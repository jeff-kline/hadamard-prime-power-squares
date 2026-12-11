# Cold statement-fidelity audit

**Initial judgment, recorded before opening the modelling-choices header or SCOPE.md.** `main` states precisely Theorem 1. The explicit matrix is a valid instance of Theorem 7, but `thm7` fixes the example sign function where the paper allows every odd sign function with the specified sum. For example, at (q=11) any one of the three lines in a residue class can supply the negative contribution. Only one such choice is used by `sigmaR`. The determinant also fixes a normalization. Unlike the sign choice, every other permitted normalization follows by a single global sign on the operator and its eigenvalue. The pinned lemmas leave the basis assertion of Lemma 3 and the operator identity of Lemma 5 implicit. The valuation guards exclude the degenerate small cyclotomic parameters from all construction claims. I find no false theorem and no unsatisfiable theorem hypotheses.

**Verdict — FAIL for full statement fidelity.** The required change to an existing numbered-theorem interface is to generalize `thm7` over the paper’s admissible sign functions. Its current conclusion is correct for the explicit example. `main` is **EQUAL** to Theorem 1. Two further statements would expose the full interfaces of Lemmas 3 and 5 promised in the scope table.

## Comparison

The paper is version 0.1.0, revision `045b1a7558d8ecc823faa99d84c0603977e707a0`. The Lean inputs are revision `72aab94ae459a5dd11305e88ae6cc2d3ad480b10`. The comparison covers Theorem 1 and §§2–4. It concerns statements and definitions only. The comparisons below use the paper’s hypotheses at each location. EQUAL includes an explicitly justified change of coordinates or normalization. A formula may be exact for one permitted choice while the theorem using it has narrower scope.

### Definitions and supporting declarations

Here $q$ is the cardinality of Lean’s base field `F`; the paper uses $F$ for the **extension**. Write $L=ℚ(ζ)$, $d=N/2$, and $ι$ for the finite-field square root of $-1$ to distinguish it from quaternion $i$.

| Lean name | Paper location | Judgment | Reason |
|---|---|---|---|
| `gmul` | §3, quadratic plane | EQUAL | Multiplication of $a+bι$ with $ι²=-1$. The polynomial is irreducible over the base field since $q≡3$ mod 4. |
| `gpow` | §3, powers of $z$ | EQUAL | Starts at $(1,0)$ and multiplies by $z$ once per successor. |
| `det` | §3, alternating form | EQUAL | Takes the allowed $δ=2ι$. Frobenius sends $ι$ to $-ι$, so the numerator is $2ι(ad-bc)$ for $(a,b),(c,d)$. |
| `eta` | §3, quadratic character | EQUAL | Integer-valued, zero at zero, $+1$ on nonzero squares and $-1$ on nonsquares. |
| `IsGen` | §3, generator of the extension units | EQUAL | In this field the nonzero points are precisely the units. Zero cannot satisfy the predicate since its only powers are zero and one, and $q²-1>1$. |
| `Cmat` | §3, definition of $C$ | EQUAL | Rows are evaluation points and columns are the chosen representatives. Both indices run from 0 through $q$ inclusive. |
| `expo` | §3, writing $x=z^r$ | EQUAL | For a generator and nonzero $x$, returns the least natural exponent. The functions applied to it are independent of the representative. |
| `Nn` (abbreviation) | §2, $N$ | EQUAL | $2^{s-1}$ throughout the paper’s $s≥2$ domain. |
| `cyc` | §2, minimal polynomial of $ζ$ | EQUAL | $X^N+1$ is the cyclotomic polynomial of order $2N=2^s$ on this domain. |
| `cyc_irreducible` | §2, cyclotomic field model | STRONGER | True for all natural $s$. At either extra input, 0 or 1, the polynomial is linear. The associated `Fact` instance packages this same assertion. |
| `Lz` (abbreviation) | §2, $ℚ(ζ)$ | EQUAL | The quotient by the irreducible polynomial gives the indicated field with a distinguished root. |
| `zeta` | §2, primitive root | EQUAL | The class of $X$ has $ζ^N=-1$, hence order $2N$ since $2N$ is a power of two. One may identify it with the paper’s chosen complex root. |
| `cyc_conj_root` | §2, conjugate root | STRONGER | $ζ^{2N-1}=ζ^{-1}$ is also a root. This remains true for $s=0,1$. |
| `cconj` | §2, conjugation on $K(j)$ | EQUAL | The $ℚ$-algebra homomorphism fixes rationals and sends $ζ$ to $ζ^{-1}$, determining conjugation on $L$. |
| `HQ` (abbreviation) | §2, $z₁+z₂i$ | EQUAL | Every quaternion has a unique such pair. Products in the construction explicitly use `hmul`. |
| `hmul` | §2, quaternion product | EQUAL | Moving $i$ past the second factor’s first coefficient conjugates it. The product of the two $i$ terms contributes $-z₂\bar w₂$. |
| `hconj` | §2, quaternion conjugation | EQUAL | Reversing the product in the second term gives $(\bar z₁,-z₂)$. |
| `hnorm` | §2, norm | EQUAL | $z₁\bar z₁+z₂\bar z₂$ lies in the fixed field $K$ inside the Lean codomain $L$. |
| `hre` | §2, real part | EQUAL | $(z₁+\bar z₁)/2$ is the scalar coefficient. It is fixed by conjugation. |
| `hinner` | §2, inner product | EQUAL | Multiplies $\bar v$ on the left of $w$ and takes the scalar part. |
| `gam` | §2, $γ$ | EQUAL | Same conjugate factors and denominator $N$. |
| `bvec` | §2, $b_m$ | EQUAL | Uses an **integer** exponent $1-m$. The basis uses exactly the values $1≤m≤d$, although the formula accepts any natural $m$. |
| `Bform` | §2, $B$ | EQUAL | Its argument $γ⟨v,w⟩$ belongs to $K$, where half the trace from $L$ equals the trace from $K$. |
| `kcoord` | §2, end of Lemma 4 proof | EQUAL | Extracts $x₁,x₂,y₁,-y₂$ in that order. Here $j=ζ^{N/2}$ and $ji=-k$. |
| `Phi` | §2, Lemma 3 coordinates | EQUAL | The trace pairs each scalar coordinate with $b_m$ in the orthonormal basis. The dual basis therefore extracts precisely the coefficient requested. |
| `IsSignPoly` | §2, before Lemma 4 | EQUAL | The parity filter selects exactly one entire parity in $[0,N)$. Any admissible coefficients on that support extend to the unused indices by $+1$. |
| `Yr` | §3, definition of $Y$ | EQUAL | For $r=2a,2a+1$, gives $(ζ^a,0),(0,ζ^a)$ respectively. The latter is $ε^a i$ in the required order. |
| `sigmaR` | §4, example before Theorem 7 | EQUAL | The remainder gives the line representative, its class quotient gives the example’s threshold, and the outer sign gives the odd extension. It selects one admissible function. |
| `tau0` | §4, opening formulas | EQUAL | Pair for $1+2(1+ε)^{-1}i$. |
| `a0` | §4, opening formulas | EQUAL | The field quotient $(1-ε)/(1+ε)$ occupies the first slot. |
| `Sig` | §4, opening formulas | EQUAL | Left multiplication of $1+i$ by $2/(1-ε)$ gives that coefficient in both slots. |
| `hpoly` | §4, $h(ζ²)$ | EQUAL | Uses the coefficients of row $k$ in degrees $0,2,…,N-2$. The caller supplies the Hadamard hypothesis. |
| `vel` | §4, $V$ | EQUAL | The two bits select parity and right multiplication by $i$. Seed rows are distinct and nonzero, and degrees below $N$ are independent in $L$. Thus parity, row and slot give distinct elements for a Hadamard seed. |
| `Fv` | §4, Theorem 7 | WEAKER | Exactly the two branches for the example $σ$, with the stated order of all three factors. The paper’s function also accepts the other admissible sign choices. |
| `Hmat` | §4, Theorem 7 | WEAKER | Exactly the indexed matrix for that example, with argument $x'-x$ and the row’s coordinate. It inherits the restriction in `Fv`. |

### Theorems in Statements.lean

| Lean name | Paper location | Judgment | Reason |
|---|---|---|---|
| `exists_isGen` | §3, opening | EQUAL | Existence of the stipulated multiplicative generator, in the coordinate model of the field. |
| `gpow_lines` | §3, opening | EQUAL | Each nonzero $x$ is a nonzero base-field multiple of a unique representative. The multiplier is then unique by field cancellation as well. |
| `gpow_card_add_one` | §3, opening | WEAKER | Gives the scalar norm and its nonsquare character. The paper also says the norm **generates** the base-field units. That follows from the order of $z$ but is absent from this conclusion. |
| `eta_det_succ` | Lemma 5 proof, simultaneous shift | EQUAL | Gives the character-valued entry identity. The underlying determinant scales by the norm. The statement itself neither asserts the uncharactered scaling law nor defines the operator $T$. |
| `Cmat_transpose` | Lemma 5, skew symmetry | STRONGER | Holds even for a nongenerator $z$, since alternation and $η(-1)=-1$ suffice, including for dependent pairs. |
| `Cmat_mul_self` | Lemma 5, square | EQUAL | The integer matrix square equals $-qI$, the same identity as over the reals for these integer entries. |
| `Phi_dot` | Lemma 3, dot product | EQUAL | States the isometry clause for every pair of quaternions. The basis clause of the same lemma has no separate declaration. |
| `Bform_mul` | Lemma 3, last clause | EQUAL | Quantifying over rational witnesses $n_u,n_a$ for the norms states their rationality and preserves both multiplicative factors. |
| `Phi_signs` | Lemma 4 | EQUAL | The pair is the left scalar multiple of $P₁+P₂i$. The conclusion is the sign condition at every coordinate. |
| `prop6` | Proposition 6 | EQUAL | Real part zero means pure. The norm is $q$. The row sum equals right multiplication by one common $μ$ at **every** exponent. The arbitrary $δ$ version follows by the sign transport below. |
| `sylvester` | §4, choice of seed | EQUAL | States the existence ingredient at every order $2^k$, including $k=0$. Section 4 needs the case $k=s-2$. It does not require a particular recursively defined seed. |
| `thm7` | Theorem 7 and final remark of §4 | WEAKER | All permitted fields, generators and seed matrices are covered. The entry signs, column Gram and dimensions agree. The sign function is fixed in the term naming the matrix. |
| `main` | Theorem 1 | EQUAL | Exactly the prime-power and congruence hypotheses, valuation and order. The integer Hadamard predicate is equivalent to the paper’s definition at this positive order. |
| `main_hyp_three` | Theorem 1 at $q=3$ | EQUAL | Auxiliary arithmetic check of the hypotheses and order 36. It asserts no matrix existence on its own. |

## Boundary and indexing checks

- **$s=0,1$.** Natural subtraction gives $N=1$ in both cases, $d=0$, $X^N+1=X+1$, $L≅ℚ$, $ζ=-1$, and conjugation is the identity. At $s=0$ the root has order two, although the root docstring would suggest one. At $s=1$ it has the stated order two. At both inputs $ζ^d=1$ cannot model quaternion $j$. Field division is total, so $γ=b_m=0$, $B=0$, $τ₀=(1,0)$, $a₀=0$ and $Σ=(1,1)$. The empty parity support allows the zero sign polynomial. There are no coordinate or seed-row indices. The two auxiliary polynomial assertions still hold. Lemmas 3 and 4 assume $s≥2$; for Proposition 6 and Theorem 7, $4∣q+1$ implies $s≥2$.
- **$s=2$ and $d=1$.** Here $ζ=j$, $N=2$, $γ=b₁=1$, and $K=ℚ$. The unique `Fin 1` basis index 0 labels $b₁$. The seed may be $[1]$ or $[-1]$. There are four coordinate labels and four distinct column tags. For example $P₁=P₂=1$ gives coefficients $(1,1,-1,1)$, including the fourth sign forced by $ji=-k$.
- **All coordinate indices.** For $s≥2$, $j²=-1$ and conjugation sends $j$ to $-j$. Writing $z_t=x_t+y_tj$ gives $y_t=(z_t-\bar z_t)/(2j)$. If $u=\sum_m u_m b_m$ is any one of the four scalar coordinates, orthonormality gives $u_m=\operatorname{Tr}_{K/ℚ}(γu b_m)=\tfrac12\operatorname{Tr}_{L/ℚ}(γu b_m)$ since $[L:K]=2$. Thus the index increment in `Phi` belongs on $b_m$, while the exponents in `hpoly` start at zero. Each row-index and column-index type of `Hmat` has size $q²·4d=2^s q²$, even though the types differ.
- **Exponents and zero.** For a generator, `expo` takes the unique discrete logarithm in $[0,q²-2]$. At $x=0$ it defaults to zero under this hypothesis. With $z=0$, `expo 0 0` instead equals 1, since $0^0=1$ and $0^1=0$. In all cases `Fv` tests zero first and uses $Σva₀$. In particular, an entry with $x'=x$ uses this branch.
- **Odd extension.** Write $r=t(q+1)+u$, $0≤u≤q$, and $u=2Nm+c$, $0≤c<2N$. Since $2N=2^s$, `sigmaR` gives the printed example at $u$ times $(-1)^t$. Shifting `Yr` by $q+1$ preserves parity and multiplies its occupied slot by $ζ^{(q+1)/2}=ζ^{Nν}=-1$, since $ν$ is odd. In each class the example has $(ν+1)/2$ contributions $+Y_c$ and $(ν-1)/2$ contributions $-Y_c$, leaving $Y_c$. The sum of these $Y_c$ is $Σ$. Both functions have period $2(q+1)$, which divides $q²-1$. They therefore descend to nonzero field elements and also represent the paper’s negative exponents. As $z^{q+1}$ generates the scalar units and has character $-1$, the extension is odd under **every** scalar unit.
- **Determinant choice.** Every permitted $δ'$ equals $a(2ι)$ for a base-field unit $a$, since the trace-zero subspace is one-dimensional. Then $C'=η(a)C$. Skew symmetry, the square and the shift identity transport, and $μ'=η(a)μ$ has the same purity and norm. The matrix in Theorem 7 does not depend on $δ$. Thus fixing $δ$ loses a named parameter but recovers every instance by an explicit formula.

## Non-vacuity and strictness

For `exists_isGen`, `gpow_lines`, `gpow_card_add_one`, `eta_det_succ`, both `Cmat` theorems, `prop6`, and `thm7`, take $F=\mathbf F_3$, $z=(1,1)$. Its square is $(0,2)$, its fourth power is $(-1,0)$ and its eighth power is one. It therefore generates all eight nonzero points. Take $x=(1,0)$ for the line theorem and, for example, $r=0,r'=1$ for the shift theorem. Here $s=2$, and $H_s=[1]$ satisfies both integer Gram conditions. The first row of $C$ is $(0,1,-1,-1)$, and the four $Y$ values are $(1,i,j,-k)$, giving $μ=i-j+k$ with norm three. Both explicit-construction theorems have actual inputs, independently of their admitted proofs.

The nonprime case also occurs. Take $q=27=3^3$, $s=2$, $H_s=[1]$ and base field $\mathbf F_3[t]/(t³-t-1)$, a field since the cubic has no root in $\mathbf F_3$. In its quadratic extension the element $z=1+tι$ has order $728=2^3·7·13$. Repeated squaring gives $z^{728}=1$, $z^{364}=-1$, $z^{104}=(2+2t+2t²)+(1+2t²)ι$, and $z^{56}=1+t$. This checks each prime divisor of 728. The resulting order in Theorem 1 is 2916.

For `Phi_dot` one may use $s=2,v=w=1$. For `Bform_mul` choose all four quaternions equal to one and both rational norms equal to one. For `Phi_signs` take the two polynomials and the four coordinates exhibited at $s=2$ above. `sylvester` has no premise and starts at $k=0$ with $[1]$. `main` admits both $q=3$ and $q=27$. The closed statement `main_hyp_three` is true by $3+1=4$ and $4·9=36$. Both polynomial helpers in Defs have no premises. **No theorem statement was found false as written.**

**A sign choice missing from Theorem 7.** Take $q=11$, $s=2$, $ν=3$, and the seed $[1]$. In class $c=0$ the representatives have exponents $0,4,8$. Their $Y$ values are $1,-1,1$. The example’s signs are $+1,-1,-1$, giving contributions $+1,+1,-1$. Swap the signs at 0 and 8, leave every other representative alone and extend oddly. The class sum and hence $Σ$ are unchanged. With $v=1$ and $x'-x=z^0=1$, $τ₀=1+i+k$ and $a₀=-j$. The $j$ entry of $H$ changes from $-1$ to $+1$ at the very same indices. This witnesses a missing allowed input, not a failure of the asserted Gram identity.

## Exactness of Theorem 1

The source definition of `IsPrimePow` on naturals requires $q=p^k$ for a prime $p$ and $k>0$. `padicValNat 2 (q+1)` is the largest exponent of two dividing the positive integer $q+1$. In `Matrix.IsHadamard` over the integers, star is trivial, and unitarity of an entry means its square is one, exactly the two signs. Mathlib asks for both Gram identities. For a square matrix of this positive order $n$, the paper’s $H^{\mathsf T}H=nI$ makes $H^{\mathsf T}/n$ the inverse over the rationals, so $HH^{\mathsf T}=nI$ as well. Integer identities are reflected by the inclusion in the rationals. Conversely the Mathlib predicate supplies the paper’s column Gram immediately. A matrix of signs over the reals also has a unique integer sign matrix with the same Gram.

Consequently the types `Fin n`, the coefficient ring and the second Gram identity add no restriction. The conclusion is existence as in the numbered theorem. Its statement requires no supplied field, generator, seed, sign function or proof of Theorem 7.

## Reconciliation with the modelling notes

The four choices in the Defs header are accurate on the construction domain. The header omits the specialization of $σ$, least-exponent convention and odd wrap, total behavior at $s=0,1$, dual-basis definition of $Φ$, handedness of its fourth coordinate, and the two different finite products indexing the matrix. The sign-function restriction is the one that removes matrices expressly covered by the numbered construction theorem.

The phase-1 scope document also needs the following qualifications when used as an inventory of pinned statements.

- Mathlib v4.36.0 already defines `Matrix.IsHadamard` in `HadamardMatrix.lean`. The nearby `Hadamard.lean` concerns entrywise products. The declarations use Mathlib’s predicate directly. The finite-field plane uses pairs and custom powers, while SCOPE proposes `AdjoinRoot` and a cyclic unit group for it.
- Lemma 3’s basis and its Gram matrix $\operatorname{Tr}_{K/ℚ}(γ b_m b_n)=δ_{mn}$ are not separately stated. With the fixed-field interpretation and dimension supplied, the isometry statement for the dual-coordinate map carries this information: its square matrix is an isometry between equal-dimensional nondegenerate spaces, so the dual-coordinate map is invertible and the $b_m$ give its orthonormal basis. The scope table names that basis clause explicitly.
- Lemma 5’s `eta_det_succ` suffices for $CT=-TC$ after wrapping indices with a minus sign and reindexing the representative sum. There is no odd-function type, shift operator $T$, or literal operator-identity declaration. Likewise `gpow_card_add_one` gives the norm’s character alone in addition to its scalar value. In general a nonsquare need not generate: in $\mathbf F_7$ the nonsquare $-1$ has order two. For this specific norm, its order is $(q²-1)/(q+1)=q-1$.
- $Γ$ is represented through the formulas for its elements. The orthogonality of $V$, the individual norm identities, and the Fourier-transform/flatness calculation are not individually pinned. The last of these leads to the column Gram that *is* stated in `thm7`. A scope entry for a proof step and a declaration stating that step are different deliverables.

To state the whole of Theorem 7, let the matrix-generating definitions accept a sign function on representatives with values $±1$ and the prescribed $Y$-weighted sum, extend it oddly, and quantify over it in the theorem. Keep the current `sigmaR` construction as its explicit instance. To match the promised Lemma 3 and Lemma 5 interfaces, add the orthonormal-basis and signed-shift statements, respectively. The existing `main` needs no change.

## Pinned source checks

The Lean manifest pins Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. These checks used that revision’s declaration bodies.

| Meaning checked | Mathlib source |
|---|---|
| Both Gram equations, unitary entries and signs | [Hadamard matrices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/HadamardMatrix.lean), [unitary membership](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/Unitary.lean) |
| Positive prime-power exponent and natural valuation | [IsPrimePow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/IsPrimePow.lean), [padicValNat](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/PadicValNat.lean) |
| Character at zero, squares and nonsquares, and least witness | [quadraticChar and quadraticCharFun](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean), [Nat.find](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Find.lean) |
| Quotient, root, field instance, image of the root and coefficient inclusion | [AdjoinRoot and liftAlgHom_root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdjoinRoot.lean), [Algebra.ofId_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Hom.lean) |
| Trace of multiplication, scalar trace and tower rule | [Algebra.trace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Defs.lean) |
| Matrix, transpose, matrix product, sizes, ordered tuple | [matrix definitions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Defs.lean), [matrix product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Mul.lean), [finite products](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/Prod.lean), [cardinality of Fin](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/Card.lean), [vector notation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fin/VecNotation.lean) |

**Coverage.** All 30 definitions and all 14 theorems in the requested inventory were compared. The table also includes the three abbreviations and two auxiliary theorems in Defs. Three cold Codex gpt-6.2-astra reviewers at xhigh effort examined the algebra, finite plane and theorem interfaces. The verdict concerns mathematical statement fidelity. Proofs were outside this audit.
