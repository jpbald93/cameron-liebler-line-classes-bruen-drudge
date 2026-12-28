### Definitions for Theorem 1.1

*   Let $q$ be a prime power, and let $M$ be the point–line incidence matrix of $\mathrm{PG}(3,q)$.
*   A *Cameron–Liebler line class* with parameter $x$ of $\mathrm{PG}(3,q)$ is a set $\mathcal L$ of lines whose characteristic vector $\chi_{\mathcal L}$ lies in the row space of $M$; equivalently, $\mathcal L$ meets every line spread in $x$ lines. Then $|\mathcal L|=x(q^2+q+1)$, the complement of $\mathcal L$ is a class with parameter $q^2+1-x$, and $x=0$ and $x=q^2+1$ occur only for the empty set and the set of all lines.
*   For $q$ odd, let $Q$ be an elliptic quadric with quadratic form $F$, and let $\eta$ be the quadratic character of $\mathbb F_q$, with $\eta(0)=0$. Let $\mathrm{Sec}(Q)$, $\mathrm{Ext}(Q)$, $\mathrm{Tan}(Q)$ be the sets of secant, external and tangent lines of $Q$, and let $T^{\pm}(Q)$ consist of the tangent lines whose points off $Q$ have $\eta(F)=\pm1$.
*   The *Bruen–Drudge classes* constructed from $Q$ are the Cameron–Liebler line classes with parameter $x=(q^2+1)/2$ defined by $\mathrm{BD}^{\pm}(Q)=\mathrm{Sec}(Q)\cup T^{\pm}(Q)$. The complement of $\mathrm{BD}^{\pm}(Q)$ is $\mathrm{Ext}(Q)\cup T^{\mp}(Q)$.
*   Let $K=\mathbb F_{q^4}\supset L=\mathbb F_{q^2}\supset F=\mathbb F_q$, identify $\mathrm{PG}(3,q)$ with $\mathrm{PG}(K)$, and let $S=K^*/F^*$ be a Singer cycle, cyclic of order $(q+1)(q^2+1)$.
*   Let $K_0=L^*/F^*$ be the subgroup of $S$ of order $q+1$, which fixes every line of the regular spread $\Sigma=\{Lv:v\in K^*\}$, and let $C$ be the subgroup of $S$ of order $q^2+1$, whose point orbits are $q+1$ elliptic quadrics partitioning the point set. Let $\mathcal Q$ denote this set of $q+1$ elliptic quadrics.
*   For $q$ odd, $C\cap K_0=\langle\sigma\rangle$ has order $2$, and $C_0$ denotes the subgroup of index $2$ of $C$, which has odd order $(q^2+1)/2$.

\begin{proposition}[Theorem 1.1]
Let $q$ be odd and let $\mathcal L$ be a Cameron–Liebler line class of $\mathrm{PG}(3,q)$ with parameter $x$, $0<x<q^2+1$, stabilised by a cyclic subgroup of order $(q^2+1)/2$ of $\mathrm{PGL}(4,q)$. Then $x=(q^2+1)/2$ and $\mathcal L$ is a Bruen–Drudge class or the complement of one. More precisely, the classes with $0<x<q^2+1$ stabilised by $C_0$ are exactly the $4(q+1)$ classes $\mathrm{BD}^{\pm}(Q)$ and $\mathrm{Ext}(Q)\cup T^{\pm}(Q)$, $Q\in\mathcal Q$.
\end{proposition}

---

### Definitions for Theorem 1.2

*   All definitions of $\mathrm{PG}(3,q)$, Cameron–Liebler line class $\mathcal L$ with parameter $x$, $S=K^*/F^*$, $C$, and $C_0$ (for $q$ odd) are as given before Theorem 1.1.

\begin{proposition}[Theorem 1.2]
Let $H\le S$ stabilise a Cameron–Liebler line class $\mathcal L$ of $\mathrm{PG}(3,q)$ with parameter $x$.
\begin{enumerate}
\item[(a)] If $\gcd(|H|,q+1)>1$, then $x\in\{0,q^2+1\}$.
\item[(b)] If $\gcd(|H|,q+1)=1$, then $|H|$ divides $x$. In particular $C$ stabilises only the empty set and the set of all lines. If $0<x<q^2+1$, then $H$ is a proper subgroup of $C$ for $q$ even, and $H\le C_0$ for $q$ odd; a class with $0<x<q^2+1$ stabilised by $C_0$ has $x=(q^2+1)/2$.
\end{enumerate}
\end{proposition}

---

### Definitions for Corollary 1.3

*   All definitions of $\mathrm{PG}(3,q)$, Cameron–Liebler line class $\mathcal L$ with parameter $x$, Singer cycle, and Bruen–Drudge class are as given before Theorem 1.1.
*   A prime is called a *primitive prime divisor* of $q^4-1$ if it divides $q^4-1$ and none of $q-1$, $q^2-1$, $q^3-1$.

\begin{proposition}[Corollary 1.3]
Let $\mathcal L$ be a Cameron–Liebler line class of $\mathrm{PG}(3,q)$ with parameter $x$ satisfying $0<x<q^2+1$ and let $G$ be its stabiliser in $\mathrm{PGL}(4,q)$.
\begin{enumerate}
\item[(a)] If the order of $g\in G$ is divisible by a primitive prime divisor of $q^4-1$, then $g$ lies in a Singer cycle, and its order divides $\gcd(x,q^2+1)$ and is coprime to $q+1$.
\item[(b)] If $q$ is even and $q^2+1$ is prime ($q=2,4,16,256$), then $|G|$ is not divisible by $q^2+1$.
\item[(c)] If $q$ is odd and $(q^2+1)/2$ is prime ($q=3,5,9,11,19,25,29,\dots$), then $|G|$ is divisible by $(q^2+1)/2$ if and only if $\mathcal L$ is a Bruen–Drudge class or the complement of one.
\end{enumerate}
\end{proposition}

---

### Definitions for Theorem 1.4

*   All definitions of $\mathrm{PG}(3,q)$, $M$, Cameron–Liebler line class $\mathcal L$ with parameter $x$, $\chi_{\mathcal L}$, $\eta$, $\mathrm{Tan}(Q)$, $T^{\pm}(Q)$, $\mathcal Q$, $\sigma$, and $C_0$ are as given before Theorem 1.1.
*   Since $MM^{\top}=(q^2+q)I+J$ is invertible, for any Cameron–Liebler line class $\mathcal L$ with parameter $x$ there is a unique rational function $c$ on points of $\mathrm{PG}(3,q)$, called the *weights* of $\mathcal L$, with $M^{\top}c=\chi_{\mathcal L}$. If $n_P$ is the number of lines of $\mathcal L$ through $P$, then $c(P)=(n_P-x)/(q^2+q)$ and $\sum_P c(P)=x$. For a collineation $g$, $\mathcal L^g$ has weights $c\circ g^{-1}$.

\begin{proposition}[Theorem 1.4]
Let $q$ be odd and let $\mathcal L$ be a Cameron–Liebler line class of $\mathrm{PG}(3,q)$ with parameter $x$ satisfying $0<x<q^2+1$ stabilised by $C_0$, with weights $c$ (so that $\chi_{\mathcal L}=M^{\top}c$). Then there are a unique quadric $Q\in\mathcal Q$, with quadratic form $F$, and a sign $\varepsilon\in\{+1,-1\}$ such that
\begin{enumerate}
\item[(a)] $c(P)-c(\sigma P)=\frac{\varepsilon}{q}\,\eta(F(P))$ for every point $P$;
\item[(b)] $\mathcal L\,\triangle\,\mathcal L^{\sigma}=\mathrm{Tan}(Q)$, and $\mathcal L\cap\mathrm{Tan}(Q)=T^{\varepsilon}(Q)$, $\mathcal L^\sigma\cap\mathrm{Tan}(Q)=T^{-\varepsilon}(Q)$.
\end{enumerate}
\end{proposition}

---

### Restatement of Equation (1)

*   Let $\mathcal L$ be a Cameron–Liebler line class of $\mathrm{PG}(3,q)$ with parameter $x$, and let $c$ be its weights.
*   For a point $P$, let $n_P$ be the number of lines of $\mathcal L$ through $P$. All $n_P$ are congruent modulo $q+1$, say to $\rho$.
*   Define $k_P=(n_P-\rho)/(q+1)\in\mathbb Z$. Then $q\,c(P)=k_P-(x-\rho)/(q+1)$, and for every line $\ell$ of $\mathrm{PG}(3,q)$,
$$
\sum_{P\in\ell}k_P=x-\rho+q\,\chi_{\mathcal L}(\ell).\tag{1}
$$

---

### Restatement of Equation (2)

*   Let $q$ be odd, let $M$ be the point–line incidence matrix of $\mathrm{PG}(3,q)$, let $\eta$ be the quadratic character of $\mathbb F_q$ with $\eta(0)=0$, and let $Q$ be an elliptic quadric in $\mathrm{PG}(3,q)$ with quadratic form $F$. Let $\mathbf 1_Q$ be the indicator function of $Q$ on points, and let $\chi_{T^+(Q)}$, $\chi_{T^-(Q)}$, $\chi_{\mathrm{Sec}(Q)}$, $\chi_{\mathrm{Tan}(Q)}$ be the characteristic vectors of the line sets $T^+(Q)$, $T^-(Q)$, $\mathrm{Sec}(Q)$, $\mathrm{Tan}(Q)$ respectively. Then
$$
M^{\top}\big(\tfrac1q\,\eta\circ F\big)=\chi_{T^+(Q)}-\chi_{T^-(Q)},\qquad M^{\top}\mathbf 1_Q=2\chi_{\mathrm{Sec}(Q)}+\chi_{\mathrm{Tan}(Q)}.\tag{2}
$$

---

### Definitions for Lemma 3.1

*   Throughout, $\mathcal L$ is a Cameron–Liebler line class of $\mathrm{PG}(3,q)$ with parameter $x$.

\begin{proposition}[Lemma 3.1]
Let $\mathcal L$ be a Cameron–Liebler line class of $\mathrm{PG}(3,q)$ with parameter $x$. Let a collineation $g$ stabilise $\mathcal L$ and fix every line of a line spread $\Sigma'$, and let $r$ be a prime dividing $q+1$ and the length of every $\langle g\rangle$-orbit on points. Then $x\in\{0,q^2+1\}$.
\end{proposition}

---

### Definitions for Lemma 3.2

*   All definitions of primitive prime divisor of $q^4-1$, Singer cycle, and $C_0$ are as given before Theorem 1.1 and Corollary 1.3.

\begin{proposition}[Lemma 3.2]
Let $r$ be a primitive prime divisor of $q^4-1$ (one exists by Zsigmondy's theorem). Every element of $\mathrm{PGL}(4,q)$ whose order is divisible by $r$ lies in exactly one Singer cycle. For $q$ odd, every cyclic subgroup of order $(q^2+1)/2$ of $\mathrm{PGL}(4,q)$ is conjugate to $C_0$.
\end{proposition}

---

### Definitions for Equation (3), Lemma 4.1, Lemma 4.2, and Equation (4)

*   Assume $q$ is odd. Let $K=\mathbb F_{q^4}\supset L=\mathbb F_{q^2}\supset F=\mathbb F_q$, and identify $\mathrm{PG}(3,q)$ with $\mathrm{PG}(K)$.
*   Let $\eta$ and $\eta_L$ be the quadratic characters of $F$ and $L$, let $\mathrm N=\mathrm N_{L/F}$, $\mathrm{Tr}=\mathrm{Tr}_{L/F}$, and $U=\{\gamma\in L:\gamma^{q+1}=1\}$.
*   Fix a non-square $\eta_0$ of $F$ and $a_0\in L$ with $a_0^2=\eta_0$ (so $a_0^q=-a_0$).
*   Let $\nu=\mathrm N_{K/L}$, defined by $\nu(v)=v^{q^2+1}$, which maps $K^*$ onto $L^*$ and $F^*$ onto $(F^*)^2$.
*   The group $C$ is the image in $S=K^*/F^*$ of $\{b\in K^*:\nu(b)\in F^*\}$, $C_0$ is the image of $\{b\in K^*:\nu(b)\in (F^*)^2\}$, and $\sigma$ is the collineation induced by multiplication with $a_0$.
*   A *direction* is an element of $P(L)=L^*/F^*$, written $\langle z\rangle$, and a *ray* is an element of $L^*/(F^*)^2$, written $[z]$; each direction consists of two rays, $[z]$ and $[\eta_0z]$.
*   A point $\langle v\rangle\in\mathrm{PG}(K)$ *lies on* the ray $[\nu(v)]$ and on the direction $\langle\nu(v)\rangle$. For a direction $d$, $Q_d\in\mathcal Q$ is the set of points on $d$. For a direction $d$, fix an $F$-linear form $a_d\colon L\to F$ with kernel $d$; then $F_d=a_d\circ\nu$ is a quadratic form on $K$ whose set of zeros is $Q_d$.
*   Let $P_0$ (resp. $P_1$) be the set of the $(q+1)/2$ directions $\langle z\rangle$ with $z$ a square (resp. a non-square) of $L$, and let $S_0$ (resp. $S_1$) be the set of the $q+1$ rays on them.
*   Fix $\epsilon\in K$ with $\epsilon^{q^2-1}=-1$. Then $e=\epsilon^2$ is a non-square of $L$, and $K=L\oplus\epsilon L$.
*   Let $a=\mathrm{PG}(L)$ and $a'=\mathrm{PG}(\epsilon L)$ be lines belonging to the regular spread $\Sigma=\{Lv:v\in K^*\}$. The map $\langle l\rangle\mapsto[l^2]$ is a bijection from the points of $a$ to $S_0$, and $\langle\epsilon l'\rangle\mapsto[-e\,l'^2]$ is a bijection from the points of $a'$ to $S_1$.

### Restatement of Equation (3)

*   With the definitions above, since $(l+\epsilon l')^{q^2}=l-\epsilon l'$, for all $l,l'\in L$,
$$
\nu(l+\epsilon l')=l^2-e\,l'^2\qquad(l,l'\in L).\tag{3}
$$

\begin{proposition}[Lemma 4.1]
Assume the definitions and conventions of Section 4 ($q$ odd). Let $l,l'\in L^*$, $s=l^2$, $t=-e\,l'^2$. The line $\ell(s,t)$ through $\langle l\rangle\in a$ and $\langle\epsilon l'\rangle\in a'$ has one point on the ray $[s]$, one on $[t]$, and two on each of the rays $[s+\mu t]$, $\mu$ a non-zero square of $F$. Every pair of rays $([s],[t])\in S_0\times S_1$ occurs. The lines $\ell(s,t)$ with $[s]$ on a direction $d\in P_0$ are the tangent lines of $Q_d$ at the two points of $a\cap Q_d$.
\end{proposition}

\begin{proposition}[Lemma 4.2]
Assume the definitions and conventions of Section 4 ($q$ odd). Let $l,l'\in L^*$, $s=l^2$, $t=-e\,l'^2$.
\begin{enumerate}
\item[(i)] $m(l,l')=\{\langle\alpha l+\alpha^q\epsilon l'\rangle:\alpha\in L^*\}$ is a line, and its point with parameter $\alpha$ lies on the ray $[\alpha^2s+\alpha^{2q}t]$, hence on the direction $\langle\gamma^{-1}s+\gamma t\rangle$ with $\gamma=\alpha^{q-1}\in U$.
\item[(ii)] The points with parameters $\alpha$ and $a_0\alpha$ lie on the two rays of one direction, and no direction carries more than two points of $m(l,l')$.
\item[(iii)] For all $s,t\in L^*$ with $s/t$ a non-square there is a line whose $q+1$ points lie, two by two, on the two rays of each of the $(q+1)/2$ directions of
$$
Y(s,t)=\{\langle\gamma^{-1}s+\gamma t\rangle:\gamma\in U\}.
$$
\end{enumerate}
\end{proposition}

### Restatement of Equation (4)

*   Let $q$ be odd and let $\mathcal L$ be a Cameron–Liebler line class of $\mathrm{PG}(3,q)$ with parameter $x$ satisfying $0<x<q^2+1$ stabilised by $C_0$, so $x=(q^2+1)/2$.
*   Let $c$ be the weights of $\mathcal L$, and let $u$ be the function on rays (also regarded as a function on $L\setminus\{0\}$, constant on rays) such that $c(P)=\frac1q\,u(r)$ for every point $P$ on the ray $r$, with $\sum_r u(r)=q$.
*   Put $u^{\pm}(z)=u(z)\pm u(\eta_0z)$ for $z\in L\setminus\{0\}$, and let $w=u^+$ be the induced function on directions with $\sum_d w(d)=q$, so $c(P)+c(\sigma P)=\frac1q w(d)$ and $c(P)-c(\sigma P)=\frac1q u^-(\nu(v))$ for $P=\langle v\rangle$ on $d$.
*   Let $k$ be the integer-valued function on rays defined from $k_P=(n_P-\rho)/(q+1)$ of (P2), so $u=k-\kappa_0$ with $\kappa_0=(x-\rho)/(q+1)$.
*   For $([s],[t])\in S_0\times S_1$, let $\chi(s,t)=\chi_{\mathcal L}(\ell(s,t))$. Then
$$
u(s)+u(t)+2\!\!\sum_{\mu\in (F^*)^2}\!\!u(s+\mu t)=q\,\chi(s,t).\tag{4}
$$

---

### Definitions for Lemma 5.1, Lemma 5.2, Lemma 5.3, Lemma 5.4, and Equation (5)

*   Assume all definitions and conventions of Section 4 ($q$ odd, $\mathcal L$ a Cameron–Liebler line class with $0<x<q^2+1$ stabilised by $C_0$, $u$, $w=u^+$, $u^-$, $k$, $\chi(s,t)$, $\ell(s,t)$, $P_0,P_1,S_0,S_1$, $a_d$).
*   Let $\varphi=k\bmod 2$, a function on rays, and let $O$ be the set of directions whose two rays have the same value of $\varphi$.

\begin{proposition}[Lemma 5.1]
Assume the definitions and hypotheses of Sections 4 and 5.
\begin{enumerate}
\item[(i)] $\chi(s,t)\equiv\varphi(s)+\varphi(t)+c_0\pmod 2$ for a constant $c_0$ (for all $([s],[t])\in S_0\times S_1$).
\item[(ii)] Of the four lines $\ell(s,t)$, $\ell(s,\eta_0t)$, $\ell(\eta_0s,t)$, $\ell(\eta_0s,\eta_0t)$ (for $([s],[t])\in S_0\times S_1$) exactly two belong to $\mathcal L$.
\item[(iii)] $O\subseteq P_0$ or $O\subseteq P_1$.
\end{enumerate}
\end{proposition}

\begin{proposition}[Lemma 5.2]
Assume the definitions and hypotheses of Sections 4 and 5. For $([s],[t])\in S_0\times S_1$ and $d=\langle s\rangle$, $d'=\langle t\rangle$:
$$
2\sum_{\mu\in F}u(t+\mu s)+w(d)=q(\chi(s,t)+\chi(\eta_0s,t))
$$
and
$$
2\sum_{\mu\in F}u(s+\mu t)+w(d')=q(\chi(s,t)+\chi(s,\eta_0t)).
$$
The sum of $u$ over an affine line of $L$ not through $0$ depends only on its direction $d$ and on the value of $\eta\circ a_d$ on the line. Every such line with direction in $P_0$ (resp. $P_1$) contains a non-square (resp. a square) of $L$.
\end{proposition}

\begin{proposition}[Lemma 5.3]
Assume the definitions and hypotheses of Sections 4 and 5. Let $o\in O\cap P_0$ and let $[s]$ be a ray on $o$. There is a sign $\varepsilon_o\in\{+1,-1\}$ such that, for all $[t]\in S_1$, $\chi(s,t)=1$ if and only if $\eta(a_o(t))=\varepsilon_o$. The same holds with $P_0,S_1$ replaced by $P_1,S_0$.
\end{proposition}

\begin{proposition}[Lemma 5.4]
Assume the definitions and hypotheses of Sections 4 and 5. Then $|O|=1$.
\end{proposition}

### Restatement of Equation (5)

*   Under the definitions and hypotheses of Sections 4 and 5, let $O=\{o\}$. Then for all $z\in L^*$,
$$
u^-(z)=\varepsilon_o\,\eta(a_o(z))\qquad(z\in L^*).\tag{5}
$$

---

### Definitions for Lemma 6.1, Lemma 6.2, Lemma 6.3, and Remark 6.4

*   Assume all definitions and hypotheses of Sections 4 and 5: $q$ is odd, $\mathcal L$ is a Cameron–Liebler line class of $\mathrm{PG}(3,q)$ with parameter $x$ satisfying $0<x<q^2+1$ stabilised by $C_0$, $O=\{o\}$, $Q=Q_o$, and $w=u^+$.
*   Let $\mathcal Y$ be the family of subsets of $P(L)$ consisting of $P_0$, $P_1$, and all sets $Y(s,t)=\{\langle\gamma^{-1}s+\gamma t\rangle:\gamma\in U\}$ with $s,t\in L^*$ and $s/t$ a non-square of $L$; every member of $\mathcal Y$ has $(q+1)/2$ elements, and $\mathcal Y$ is invariant under multiplication by $L^*$.
*   For a condition $E$, $[E]$ denotes the Iverson bracket (taking value $1$ if $E$ holds and $0$ if $E$ does not hold).

\begin{proposition}[Lemma 6.1]
Assume the definitions and hypotheses of Section 6. There is $c_3\in\{0,1\}$ such that for every $Y\in\mathcal Y$: $\sum_{d\in Y}w(d)=q\,[o\in Y]$ if $c_3=0$, and $\sum_{d\in Y}w(d)=q\,[o\notin Y]$ if $c_3=1$.
\end{proposition}

\begin{proposition}[Lemma 6.2]
Let $q$ be odd, $F=\mathbb F_q$, $L=\mathbb F_{q^2}$, $U=\{\gamma\in L:\gamma^{q+1}=1\}$, and $\eta_L$ be the quadratic character of $L$. Let $\psi$ be a multiplicative character of $L^*$ which is trivial on $F^*$ and different from the trivial character and from $\eta_L$, and put $\mathcal S(z)=\sum_{\gamma\in U}\psi(\gamma^{-1}+\gamma z)$ for $z\in L$, with $\psi(0)=0$. Then
$$
\sum_{z}|\mathcal S(z)|^2\ge(q+1)^2,
$$
the sum being over the non-squares $z$ of $L$. In particular $\mathcal S(z)\neq0$ for some non-square $z$ of $L$.
\end{proposition}

\begin{proposition}[Lemma 6.3]
Assume the definitions of Section 6 ($q$ odd). The indicator functions of the sets in $\mathcal Y$ span the space of all complex functions on $P(L)$.
\end{proposition}

\begin{proposition}[Remark 6.4]
Assume the definitions and hypotheses of Sections 4, 5, and 6. The proof of Theorem 1.4 uses only the lines $\ell(s,t)$ and the equation $\sum_r u(r)=q$; the last step uses only the lines of Lemma 4.2, the spread lines and the fact $|O|=1$. For $q=3$ the bound $(q+1)^2$ of Lemma 6.2 is $16$ and the smallest value of the sum $\sum_z |\mathcal S(z)|^2$ (over the non-squares $z$ of $L$) over the characters $\psi$ is $32$; for $q=5$ they are $36$ and $48$.
\end{proposition}

---

### Definitions for Remark 8.1, Problem 8.2, Problem 8.3, and Remark 8.4

*   All definitions from Sections 1–6 apply. In Remark 8.1, for $([s],[t])\in S_0\times S_1$, $h_{s,t}$ denotes the function on directions $P(L)$ with $h_{s,t}(\langle s+\mu t\rangle)=\eta(\mu)$ (for $\mu\in F^*$) and $h_{s,t}(\langle s\rangle)=h_{s,t}(\langle t\rangle)=0$; $\langle\cdot,\cdot\rangle$ denotes the standard inner product of functions on directions; and $\delta_o$ denotes the Kronecker delta function at the direction $o$.
*   In Remark 8.4, for a plane $\pi$ and a point $R$ in $\mathrm{PG}(3,q)$, $\chi_{\mathrm{line}(\pi)}$ and $\chi_{\mathrm{star}(R)}$ denote the characteristic vectors of the set of all lines in $\pi$ and the set of all lines through $R$, respectively.

\begin{proposition}[Remark 8.1]
Assume the definitions and hypotheses of Sections 4, 5, and 6. The computations suggest that the lines $\ell(s,t)$ alone determine $\mathcal L$. Writing $h_{s,t}$ for the function on directions with $h_{s,t}(\langle s+\mu t\rangle)=\eta(\mu)$ and $h_{s,t}(\langle s\rangle)=h_{s,t}(\langle t\rangle)=0$, the difference of (4) for $(s,t)$ and $(s,\eta_0t)$ gives $\langle w,h_{s,t}\rangle=0$ if $[s]$ lies on $o$ and $\langle w\mp q\delta_o,h_{s,t}\rangle=0$ otherwise, with a sign depending only on the direction of $s$; if for some direction $A\in P_0\setminus\{o\}$ the functions $h_{s,t}$ with $[s]$ on $o$ or on $A$ span the functions on directions with sum $0$, then $w=w_*$ follows. This rank condition was verified by exact computation for all odd prime powers $q<2000$ (for $q\le349$ for all $A$; exactly four $A$ seem to fail for $q=169$ and for $q=289$). Whether this condition always holds is open.
\end{proposition}

\begin{proposition}[Problem 8.2]
Assume $q$ is odd and let $C_0$ be as in Section 1. Which Cameron–Liebler line classes of $\mathrm{PG}(3,q)$ are stabilised by a proper subgroup of $C_0$, for instance one of prime order $r$? By Theorem 1.2, $r$ divides $x$. The first case not covered by Corollary 1.3(c) or by previously known results is $q=13$, where $(q^2+1)/2=5\cdot17$; for $r=17$ only $x=85$ remains.
\end{proposition}

\begin{proposition}[Problem 8.3]
For $q$ even, let $C$ be the subgroup of order $q^2+1$ of the Singer cycle $S$ of $\mathrm{PG}(3,q)$. Is there a Cameron–Liebler line class of $\mathrm{PG}(3,q)$ with parameter $x$ satisfying $0<x<q^2+1$ stabilised by a non-trivial (proper) subgroup of $C$? For $q=8$ there is none for the subgroup of order $13$. For the subgroup of order $5$ only $x=20$ and $x=25$ (and the complementary parameters) remain.
\end{proposition}

\begin{proposition}[Remark 8.4]
Let $q$ be odd, let $Q\in\mathcal Q$, and let $\varepsilon\in\{+1,-1\}$. The group $C_0$ is needed in the last step: the condition $\mathcal L\cap\mathrm{Tan}(Q)=T^{\varepsilon}(Q)$ of Theorem 1.4(b) does not force a Cameron–Liebler line class $\mathcal L$ to be a Bruen–Drudge class or the complement of one. Let $R\in Q$ and let $\pi$ be the tangent plane of $Q$ at $R$. The $q^2$ lines through $R$ not in $\pi$ are secants of $Q$, the $q^2$ lines of $\pi$ not through $R$ are external lines of $Q$, and exchanging these two sets in $\mathrm{BD}^{\varepsilon}(Q)$ changes the characteristic vector by $\chi_{\mathrm{line}(\pi)}-\chi_{\mathrm{star}(R)}$; so the result is again a Cameron–Liebler line class with parameter $(q^2+1)/2$. It contains the same tangent lines of $Q$, but neither all nor none of the secants.
\end{proposition}

---

### Ambiguities

1.  **Notation $F$:** In Section 1 and Section 2, $F$ is used both for the base field $\mathbb F_q$ and for the quadratic form of an elliptic quadric $Q$ (in Section 4 the quadratic form for $Q_d$ is denoted $F_d$).
2.  **Undefined symbol $w_*$ in Remark 8.1:** Remark 8.1 states "then $w=w_*$ follows", but the symbol $w_*$ is not defined in the provided text (presumably it refers to the weight function $w$ of a Bruen–Drudge class or its complement).
3.  **Reference to missing Section 7:** Problem 8.2 refers to "(§7)", which is omitted from the provided text.
4.  **Bracket notation $[o\in Y]$ and $[o\notin Y]$ in Lemma 6.1:** The square brackets $[z]$ are defined in Section 4 as the ray of $z\in L^*$, whereas in Lemma 6.1 the same brackets are used without explicit definition as Iverson brackets for the truth value ($1$ or $0$) of the conditions $o\in Y$ and $o\notin Y$.
5.  **Well-definedness of $h_{s,t}$ in Remark 8.1:** In Remark 8.1, $h_{s,t}$ is defined by $h_{s,t}(\langle s+\mu t\rangle)=\eta(\mu)$, which depends on the choice of representatives $s,t\in L^*$ (since replacing $t$ by $\eta_0 t$ negates $\eta(\mu)$), matching the notation $(s,t)$ rather than $([s],[t])$.