# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fillman–Lim Question 2 on closure of gap-rich sets

## Original statement

    Call a set gap-rich when it satisfies the Schrödinger transfer matrix criterion below. Which, if any, of the following closure assertions holds?
    
    1. For every positive integer $k$ and all gap-rich sets $X_1,X_2\subseteq\mathbb{R}^k$, the union $X_1\cup X_2$ is gap-rich.
    2. For every positive integer $k$ and all gap-rich sets $X_1,X_2\subseteq\mathbb{R}^k$, the Minkowski sum $X_1+X_2=\{x+y:x\in X_1,\ y\in X_2\}$ is gap-rich.
    3. For all positive integers $k,\ell$ and all gap-rich sets $X_1\subseteq\mathbb{R}^k$ and $X_3\subseteq\mathbb{R}^{\ell}$, the Cartesian product $X_1\times X_3$ is gap-rich as a subset of $\mathbb{R}^{k+\ell}$, with the coordinates of $X_1$ first.
    
    The Lean target asserts that at least one of the three universal closure assertions holds.

## Source or original work

    Jake Fillman and Yi-Sheng Lim, On the identification of certain classes of gap-rich sets, arXiv:2609.21029v1 (17 September 2026), DOI 10.48550/arXiv.2609.21029. §6, Question 2, p. 20, including the three operations and the paragraph immediately following the question.

## Definitions and assumptions

    A word over $X\subseteq\mathbb{R}^k$ is a finite, nonempty sequence of blocks in $X$. For words $w=(w_0,\dots,w_{m-1})$ and $y=(y_0,\dots,y_{n-1})$, define their periodic distance by
    $$
    d(w,y)=\max_{0\le j<mn}\lVert w_{j\bmod m}-y_{j\bmod n}\rVert_2.
    $$
    For a scalar $a$ and energy $E\in\mathbb{R}$, set
    $$
    T_E(a)=\begin{pmatrix} E-a & -1 \\ 1 & 0\end{pmatrix}.
    $$
    For a word $y$ of $n$ blocks, concatenate their coordinates in order to obtain $(a_1,\dots,a_{kn})$ and set $T_E(y)=T_E(a_{kn})\cdots T_E(a_1)$.
    
    The set $X$ is gap-rich if there is a discrete set $S\subseteq\mathbb{R}$ such that for every $E\in\mathbb{R}\setminus S$, every word $w$ over $X$, and every $\varepsilon>0$, there is a word $y$ over $X$ with $d(w,y)<\varepsilon$ and $|\operatorname{tr} T_E(y)|>2$. The length of $y$ can be any positive integer.
