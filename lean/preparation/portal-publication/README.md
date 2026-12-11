# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharp smallest singular value exponent for Markovian divisible quantum channels

## Original statement

    For each positive integer $d$, determine exactly which positive real exponents $p$ satisfy
    $$0\leq \det T \leq \bigl(s_{\min}(T)\bigr)^p$$
    for **every** infinitesimally Markovian divisible quantum channel $T:M_d(\mathbb C)\to M_d(\mathbb C)$.
    
    The exact-answer assertion in the Lean target is that every positive exponent works in dimension one. For $d\geq2$, the admissible exponents are exactly
    $$0<p\leq \frac{2d}{1+\sqrt{2}}.$$
    Thus the endpoint must work for every such channel, and for each larger exponent there must be a channel of that dimension that violates the bound. The endpoint is the value to establish in the formalization. The source supplies a bound on each side of the optimization.

## Source or original work

    Matthias C. Caro and Benedikt R. Graswald, Necessary Criteria for Markovian Divisibility of Linear Maps. In the fixed arXiv revision, see the question on page fourteen immediately before Example Four dot Twelve and the first paragraph of follow-up questions in Section Five on page twenty-two.

## Definitions and assumptions

    A quantum channel is a complex-linear, completely positive, trace-preserving map. Use the Hilbert–Schmidt inner product $\langle X,Y\rangle=\operatorname{tr}(X^\dagger Y)$ on $M_d(\mathbb C)$, so $s_{\min}(T)=\min_{\|X\|_F=1}\|T(X)\|_F$ is the smallest singular value of the entire channel as a linear map. The determinant is the signed, real determinant of this superoperator. It is real because the channel preserves Hermitian matrices.
    
    Let $\mathcal G_d$ consist of all generators of the form
    $$\mathcal L(X)=\mathrm i(XH-HX)+\sum_{j=1}^n\left(V_jXV_j^\dagger-\tfrac12(V_j^\dagger V_j X+X V_j^\dagger V_j)\right),$$
    where $H=H^\dagger\in M_d(\mathbb C)$, $n$ is a nonnegative integer and $V_j\in M_d(\mathbb C)$. Infinitesimal Markovian divisibility means membership in the closure of the products of $\exp(\mathcal L)$ with $\mathcal L\in\mathcal G_d$. This is the equivalent formulation from the scaling argument in Remarks Three dot Three and Three dot Four. Equivalently one first takes the maps which, for every positive tolerance, factor exactly into such exponentials with all factors within that tolerance of the identity, and then takes the closure. Finite-dimensional closure can be taken entrywise in the matrix-unit basis, and includes singular channels. A zero smallest singular value has zero positive real power.
