## 1. Introduction

A *Cameron–Liebler line class* with parameter $x$ of $\mathrm{PG}(3,q)$ is a set $\mathcal L$ of lines whose characteristic vector $\chi_{\mathcal L}$ lies in the row space of the point–line incidence matrix $M$; equivalently $\mathcal L$ meets every line spread in $x$ lines . Then $|\mathcal L|=x(q^2+q+1)$, the complement of $\mathcal L$ is a class with parameter $q^2+1-x$, and $x=0$ and $x=q^2+1$ occur only for the empty set and the set of all lines. For $q$ odd, Bruen and Drudge  constructed classes with $x=(q^2+1)/2$ from an elliptic quadric $Q$ with quadratic form $F$. Let $\eta$ be the quadratic character of $\mathbb F_q$, with $\eta(0)=0$. The points off $Q$ fall into two sets according to $\eta(F(P))=\pm1$, every tangent line has its $q$ points off $Q$ in one of the two sets, and

$$
\mathrm{BD}^{\pm}(Q)=\mathrm{Sec}(Q)\cup T^{\pm}(Q)
$$

are Cameron–Liebler line classes; here $\mathrm{Sec}(Q)$, $\mathrm{Ext}(Q)$, $\mathrm{Tan}(Q)$ are the sets of secant, external and tangent lines of $Q$ and $T^{\pm}(Q)$ consists of the tangent lines whose points off $Q$ have $\eta(F)=\pm1$. The complement of $\mathrm{BD}^{\pm}(Q)$ is $\mathrm{Ext}(Q)\cup T^{\mp}(Q)$.

Most known classes were found by prescribing a group, above all the cyclic group of order $q^2+q+1$ fixing a point and a plane ; the survey  lists the known examples with their groups. This note treats the other large cyclic groups of $\mathrm{PG}(3,q)$, the subgroups of a Singer cycle. Let $K=\mathbb F_{q^4}\supset L=\mathbb F_{q^2}\supset F=\mathbb F_q$, identify $\mathrm{PG}(3,q)$ with $\mathrm{PG}(K)$, and let $S=K^*/F^*$, cyclic of order $(q+1)(q^2+1)$. It contains the group $K_0=L^*/F^*$ of order $q+1$, which fixes every line of the regular spread $\Sigma=\{Lv:v\in K^*\}$, and the group $C$ of order $q^2+1$, whose point orbits are $q+1$ elliptic quadrics partitioning the point set ; we call this set of quadrics $\mathcal Q$. For $q$ odd, $C\cap K_0=\langle\sigma\rangle$ has order $2$, and $C_0$ denotes the subgroup of index $2$ of $C$; its order $(q^2+1)/2$ is odd.

**Theorem 1.1.** Let $q$ be odd and let $\mathcal L$ be a Cameron–Liebler line class of $\mathrm{PG}(3,q)$ with parameter $x$, $0<x<q^2+1$, stabilised by a cyclic subgroup of order $(q^2+1)/2$ of $\mathrm{PGL}(4,q)$. Then $x=(q^2+1)/2$ and $\mathcal L$ is a Bruen–Drudge class or the complement of one. More precisely, the classes with $0<x<q^2+1$ stabilised by $C_0$ are exactly the $4(q+1)$ classes $\mathrm{BD}^{\pm}(Q)$ and $\mathrm{Ext}(Q)\cup T^{\pm}(Q)$, $Q\in\mathcal Q$.

The group $C_0$ is the right one to look at because of the following consequence of .

**Theorem 1.2** (). Let $H\le S$ stabilise a Cameron–Liebler line class $\mathcal L$ with parameter $x$. (a) If $\gcd(|H|,q+1)>1$, then $x\in\{0,q^2+1\}$. (b) If $\gcd(|H|,q+1)=1$, then $|H|$ divides $x$. In particular $C$ stabilises only the empty set and the set of all lines. If $0<x<q^2+1$, then $H$ is a proper subgroup of $C$ for $q$ even, and $H\le C_0$ for $q$ odd; a class with $0<x<q^2+1$ stabilised by $C_0$ has $x=(q^2+1)/2$.

The same argument shows that the torus of order $(q+1)^2$ fixing two skew lines stabilises only the empty set and the set of all lines, because it contains the kernel of a regular spread. Theorems 1.1 and 1.2 give:

**Corollary 1.3.** Let $\mathcal L$ be a Cameron–Liebler line class of $\mathrm{PG}(3,q)$ with $0<x<q^2+1$ and let $G$ be its stabiliser in $\mathrm{PGL}(4,q)$. Call a prime a *primitive prime divisor* of $q^4-1$ if it divides $q^4-1$ and none of $q-1$, $q^2-1$, $q^3-1$. (a) If the order of $g\in G$ is divisible by a primitive prime divisor of $q^4-1$, then $g$ lies in a Singer cycle, and its order divides $\gcd(x,q^2+1)$ and is coprime to $q+1$. (b) If $q$ is even and $q^2+1$ is prime ($q=2,4,16,256$), then $|G|$ is not divisible by $q^2+1$. (c) If $q$ is odd and $(q^2+1)/2$ is prime ($q=3,5,9,11,19,25,29,\dots$), then $|G|$ is divisible by $(q^2+1)/2$ if and only if $\mathcal L$ is a Bruen–Drudge class or the complement of one.

On the way to Theorem 1.1 we prove the following statement, which uses only part of the lines.

**Theorem 1.4.** Let $q$ be odd and let $\mathcal L$ be a Cameron–Liebler line class with $0<x<q^2+1$ stabilised by $C_0$, with weights $c$ (so that $\chi_{\mathcal L}=M^{\top}c$). Then there are a unique quadric $Q\in\mathcal Q$, with quadratic form $F$, and a sign $\varepsilon$ such that (a) $c(P)-c(\sigma P)=\frac{\varepsilon}{q}\,\eta(F(P))$ for every point $P$; (b) $\mathcal L\,\triangle\,\mathcal L^{\sigma}=\mathrm{Tan}(Q)$, and $\mathcal L\cap\mathrm{Tan}(Q)=T^{\varepsilon}(Q)$, $\mathcal L^\sigma\cap\mathrm{Tan}(Q)=T^{-\varepsilon}(Q)$.

## 2. Preliminaries

Throughout, $\mathcal L$ is a Cameron–Liebler line class with parameter $x$, and $M$ is the point–line incidence matrix of $\mathrm{PG}(3,q)$.

**(P1) Weights.** $MM^{\top}=(q^2+q)I+J$ is invertible, so there is a unique rational function $c$ on points with $M^{\top}c=\chi_{\mathcal L}$: $\sum_{P\in\ell}c(P)\in\{0,1\}$ for every line $\ell$, with value $1$ exactly on $\mathcal L$. If $n_P$ is the number of lines of $\mathcal L$ through $P$, then $c(P)=(n_P-x)/(q^2+q)$ and $\sum_P c(P)=x$. By uniqueness, $c$ is constant on the point orbits of every collineation group stabilising $\mathcal L$, and for a collineation $g$ the class $\mathcal L^{g}$ has weights $c\circ g^{-1}$.

**(P2) Residue.** For an incident point–plane pair $(P,\pi)$, $n_P+m_\pi=x+(q+1)\,|\{\ell\in\mathcal L:P\in\ell\subset\pi\}|$, where $m_\pi$ is the number of lines of $\mathcal L$ in $\pi$ . As any two points lie in a common plane, all $n_P$ are congruent modulo $q+1$, say to $\rho$. Put $k_P=(n_P-\rho)/(q+1)\in\mathbb Z$. Then $q\,c(P)=k_P-(x-\rho)/(q+1)$ and, for every line $\ell$,

$$
\sum_{P\in\ell}k_P=x-\rho+q\,\chi_{\mathcal L}(\ell).\tag{1}
$$

**(P3) Bruen–Drudge.** Let $q$ be odd and $Q$ an elliptic quadric with form $F$. On a secant line $\eta(F)$ takes each of the values $\pm1$ at $(q-1)/2$ points, on an external line at $(q+1)/2$ points, and on a tangent line it is constant on the $q$ points off $Q$. Hence

$$
M^{\top}\big(\tfrac1q\,\eta\circ F\big)=\chi_{T^+(Q)}-\chi_{T^-(Q)},\qquad M^{\top}\mathbf 1_Q=2\chi_{\mathrm{Sec}(Q)}+\chi_{\mathrm{Tan}(Q)}.\tag{2}
$$

**(P4) Radon inversion.** A function $f$ on $\mathrm{AG}(2,q)$ whose sum over every line is $0$ vanishes identically: $q f(v)=\sum_{\ell\ni v}\sum_{\ell}f-\sum_{\mathrm{AG}(2,q)}f$.

**(P5) Quadratic character sums.** Let $q$ be odd and $\alpha,\beta\in F$, $\beta\neq0$. Then $\sum_{\mu\in F}\eta(\alpha+\mu\beta)=0$, and if also $\alpha\ne0$, then $\sum_{\mu\in F^*}\eta(\mu)\eta(\alpha+\mu\beta)=\sum_{\nu\in F^*}\eta(\alpha\nu+\beta)=-\eta(\beta)$. A product of two linearly independent linear forms on $F^2$ takes non-zero square values at exactly $(q-1)/2$ points of $\mathrm{PG}(1,q)$, and non-square values at $(q-1)/2$ points.

**(P6) Weil's bound.** Let $\theta$ be a multiplicative character of order $m>1$ of a finite field with $Q$ elements, $\theta(0)=0$, and let $f$ be a polynomial over this field which is not a constant times an $m$-th power. If $f$ has $d$ distinct roots in its splitting field, then $|\sum_z\theta(f(z))|\le(d-1)\sqrt Q$ .

## 3. Subgroups of a Singer cycle

**Lemma 3.1** (). Let $g$ stabilise $\mathcal L$ and fix every line of a line spread $\Sigma'$, and let $r$ be a prime dividing $q+1$ and the length of every $\langle g\rangle$-orbit on points. Then $x\in\{0,q^2+1\}$.

**Lemma 3.2.** Let $r$ be a primitive prime divisor of $q^4-1$; one exists by Zsigmondy's theorem . Every element of $\mathrm{PGL}(4,q)$ whose order is divisible by $r$ lies in exactly one Singer cycle. For $q$ odd, every cyclic subgroup of order $(q^2+1)/2$ of $\mathrm{PGL}(4,q)$ is conjugate to $C_0$.

## 4. The model for C₀

From now on $q$ is odd. Let $\eta$ and $\eta_L$ be the quadratic characters of $F$ and $L$, $\mathrm N=\mathrm N_{L/F}$, $\mathrm{Tr}=\mathrm{Tr}_{L/F}$, $U=\{\gamma\in L:\gamma^{q+1}=1\}$, and fix a non-square $\eta_0$ of $F$ and $a_0\in L$ with $a_0^2=\eta_0$; note that $\eta_L=\eta\circ\mathrm N$, that all elements of $F$ and of $U$ are squares in $L$, and that $a_0^{q}=-a_0$. Let $\nu=\mathrm N_{K/L}$, $\nu(v)=v^{q^2+1}$; it maps $K^*$ onto $L^*$ and $F^*$ onto $(F^*)^2$. The group $C$ is the image of $\{b\in K^*:\nu(b)\in F^*\}$, $C_0$ is the image of $\{b:\nu(b)\in (F^{*})^2\}$, and $\sigma$ is induced by multiplication with $a_0$.

A *direction* is an element of $P(L)=L^*/F^*$, written $\langle z\rangle$, and a *ray* is an element of $L^*/(F^*)^2$, written $[z]$; each direction consists of two rays, $[z]$ and $[\eta_0z]$. We say that the point $\langle v\rangle$ *lies on* the ray $[\nu(v)]$ and on the direction $\langle\nu(v)\rangle$. Two points lie in the same $C_0$-orbit if and only if they lie on the same ray, so the $C_0$-orbits correspond to the $2(q+1)$ rays, and each has $(q^2+1)/2$ points; $\sigma$ maps the points on $[z]$ to the points on $[\eta_0z]$; and the orbits of $C$, the quadrics of $\mathcal Q$, correspond to the directions: $Q_d$ is the set of points on the direction $d$. Let $P_0$ (resp. $P_1$) be the set of the $(q+1)/2$ directions $\langle z\rangle$ with $z$ a square (resp. a non-square) of $L$, and $S_0$ (resp. $S_1$) the set of the $q+1$ rays on them. For a direction $d$ fix an $F$-linear form $a_d\colon L\to F$ with kernel $d$; then $F_d=a_d\circ\nu$ is a quadratic form on $K$ whose set of zeros is $Q_d$.

Fix $\epsilon\in K$ with $\epsilon^{q^2-1}=-1$. Then $e=\epsilon^2$ is a non-square of $L$, $K=L\oplus\epsilon L$, and since $(l+\epsilon l')^{q^2}=l-\epsilon l'$,

$$
\nu(l+\epsilon l')=l^2-e\,l'^2\qquad(l,l'\in L).\tag{3}
$$

The lines $a=\mathrm{PG}(L)$ and $a'=\mathrm{PG}(\epsilon L)$ belong to $\Sigma$. The map $\langle l\rangle\mapsto[l^2]$ is a bijection from the points of $a$ to $S_0$, and $\langle \epsilon l'\rangle\mapsto[-e\,l'^2]$ is a bijection from the points of $a'$ to $S_1$.

**Lemma 4.1.** Let $l,l'\in L^*$, $s=l^2$, $t=-e\,l'^2$. The line $\ell(s,t)$ through $\langle l\rangle\in a$ and $\langle\epsilon l'\rangle\in a'$ has one point on the ray $[s]$, one on $[t]$, and two on each of the rays $[s+\mu t]$, $\mu$ a non-zero square of $F$. Every pair of rays $([s],[t])\in S_0\times S_1$ occurs. The lines $\ell(s,t)$ with $[s]$ on a direction $d\in P_0$ are the tangent lines of $Q_d$ at the two points of $a\cap Q_d$.

**Lemma 4.2.** Let $l,l'\in L^*$, $s=l^2$, $t=-e\,l'^2$. (i) $m(l,l')=\{\langle\alpha l+\alpha^q\epsilon l'\rangle:\alpha\in L^*\}$ is a line, and its point with parameter $\alpha$ lies on the ray $[\alpha^2s+\alpha^{2q}t]$, hence on the direction $\langle\gamma^{-1}s+\gamma t\rangle$ with $\gamma=\alpha^{q-1}\in U$. (ii) The points with parameters $\alpha$ and $a_0\alpha$ lie on the two rays of one direction, and no direction carries more than two points of $m(l,l')$. (iii) For all $s,t\in L^*$ with $s/t$ a non-square there is a line whose $q+1$ points lie, two by two, on the two rays of each of the $(q+1)/2$ directions of

$$
Y(s,t)=\{\langle\gamma^{-1}s+\gamma t\rangle:\gamma\in U\}.
$$

Let $\mathcal L$ be as in Theorem 1.4. By Theorem 1.2, $x=(q^2+1)/2$. By (P1) the weights are $c(P)=\frac1q\,u(r)$ for $P$ on the ray $r$, for a function $u$ on rays, and $\sum_r u(r)=q$. We also regard $u$ as a function on $L\setminus\{0\}$, constant on rays, and put $u^{\pm}(z)=u(z)\pm u(\eta_0z)$; then $w=u^+$ is a function on directions with $\sum_d w(d)=q$, and $c(P)+c(\sigma P)=\frac1q w(d)$, $c(P)-c(\sigma P)=\frac1q u^-(\nu(v))$ for $P=\langle v\rangle$ on $d$. By (P2), $u=k-\kappa_0$ with $k$ integer valued on rays and $\kappa_0=(x-\rho)/(q+1)$. For $([s],[t])\in S_0\times S_1$ let $\chi(s,t)=\chi_{\mathcal L}(\ell(s,t))$. By Lemma 4.1,

$$
u(s)+u(t)+2\!\!\sum_{\mu\in (F^*)^2}\!\!u(s+\mu t)=q\,\chi(s,t).\tag{4}
$$

## 5. The special quadric

Let $\varphi=k \bmod 2$, a function on rays, and let $O$ be the set of directions whose two rays have the same value of $\varphi$.

**Lemma 5.1.** (i) $\chi(s,t)\equiv\varphi(s)+\varphi(t)+c_0\pmod 2$ for a constant $c_0$. (ii) Of the four lines $\ell(s,t)$, $\ell(s,\eta_0t)$, $\ell(\eta_0s,t)$, $\ell(\eta_0s,\eta_0t)$ exactly two belong to $\mathcal L$. (iii) $O\subseteq P_0$ or $O\subseteq P_1$.

**Lemma 5.2.** For $([s],[t])\in S_0\times S_1$ and $d=\langle s\rangle$, $d'=\langle t\rangle$: $2\sum_{\mu\in F}u(t+\mu s)+w(d)=q(\chi(s,t)+\chi(\eta_0s,t))$ and $2\sum_{\mu\in F}u(s+\mu t)+w(d')=q(\chi(s,t)+\chi(s,\eta_0t))$. The sum of $u$ over an affine line of $L$ not through $0$ depends only on its direction $d$ and on the value of $\eta\circ a_d$ on the line. Every such line with direction in $P_0$ (resp. $P_1$) contains a non-square (resp. a square) of $L$.

**Lemma 5.3.** Let $o\in O\cap P_0$ and let $[s]$ be a ray on $o$. There is a sign $\varepsilon_o$ such that, for all $[t]\in S_1$, $\chi(s,t)=1$ if and only if $\eta(a_o(t))=\varepsilon_o$. The same holds with $P_0,S_1$ replaced by $P_1,S_0$.

**Lemma 5.4.** $|O|=1$.

$$
u^-(z)=\varepsilon_o\,\eta(a_o(z))\qquad(z\in L^*).\tag{5}
$$

This is (a) with $Q=Q_o$, $F=F_o=a_o\circ\nu$, $\varepsilon=\varepsilon_o$; $Q_o$ is the set of zeros of the quadratic form $F_o$ and has $q^2+1$ points, so it is an elliptic quadric . By (P1) and (2), $\chi_{\mathcal L}-\chi_{\mathcal L^\sigma}=M^{\top}(c-c\circ\sigma)=\varepsilon(\chi_{T^+(Q)}-\chi_{T^-(Q)})$, which is (b). $Q$ is unique by (b). *q.e.d.*

## 6. The last step

Keep the notation: $\mathcal L$ is stabilised by $C_0$, $0<x<q^2+1$, $O=\{o\}$, $Q=Q_o$, $w=u^+$. Let $\mathcal Y$ be the family consisting of $P_0$, $P_1$ and all sets $Y(s,t)$, $s,t\in L^*$, $s/t$ a non-square; every member has $(q+1)/2$ elements, and $\mathcal Y$ is invariant under multiplication by $L^*$.

**Lemma 6.1.** There is $c_3\in\{0,1\}$ such that for every $Y\in\mathcal Y$: $\sum_{d\in Y}w(d)=q\,[o\in Y]$ if $c_3=0$, and $\sum_{d\in Y}w(d)=q\,[o\notin Y]$ if $c_3=1$.

**Lemma 6.2.** Let $\psi$ be a character of $L^*$ which is trivial on $F^*$ and different from the trivial character and from $\eta_L$, and put $\mathcal S(z)=\sum_{\gamma\in U}\psi(\gamma^{-1}+\gamma z)$ for $z\in L$, with $\psi(0)=0$. Then $\sum_{z}|\mathcal S(z)|^2\ge(q+1)^2$, the sum being over the non-squares $z$ of $L$. In particular $\mathcal S(z)\neq0$ for some non-square $z$.

$$
|\mathcal S(z)|^2=\sum_{\gamma,\gamma'\in U}\overline{\psi(\gamma)}\,\psi(\gamma')\,\psi(1+\gamma^2z)\,\overline{\psi(1+\gamma'^2z)} .
$$

Let $A=\sum_{z\in L}|\mathcal S(z)|^2$ and $T=\sum_{z\in L}\eta_L(z)|\mathcal S(z)|^2$. For the $2(q+1)$ pairs with $\gamma'=\pm\gamma$ the product of the first two factors is $\psi(\pm1)=1$ and the product of the last two is $1$ for $z\ne-\gamma^{-2}$ and $0$ otherwise; these pairs contribute $2(q+1)(q^2-1)$ to $A$ and $-2(q+1)\eta_L(-\gamma^{-2})=-2(q+1)$ to $T$. Let $\gamma'^2\neq\gamma^2$. The map $z\mapsto(1+\gamma^2z)/(1+\gamma'^2z)$ is a bijection of $L\cup\{\infty\}$ which maps $\infty$ to $\gamma^2/\gamma'^2$, so $\sum_{z\in L}\psi(1+\gamma^2z)\overline{\psi(1+\gamma'^2z)}=\sum_{y\in L}\psi(y)-\psi(\gamma^2/\gamma'^2)=-\psi(\gamma^2/\gamma'^2)$, and these pairs contribute $-\sum_{\gamma'\ne\pm\gamma}\psi(\gamma/\gamma')=2(q+1)-|\sum_\gamma\psi(\gamma)|^2=2(q+1)$ to $A$. Thus $A=2(q+1)q^2$. For $T$, let $\theta$ be a generator of the character group of $L^*$, $\psi=\theta^{j}$ and $f(z)=z^{(q^2-1)/2}(1+\gamma^2z)^{j}(1+\gamma'^2z)^{q^2-1-j}$ with $0<j<q^2-1$; then $\eta_L(z)\psi(1+\gamma^2z)\overline{\psi(1+\gamma'^2z)}=\theta(f(z))$, $f$ has three distinct roots and is not a constant times a $(q^2-1)$-th power, so by (P6) the inner sum has absolute value at most $2q$. Hence $T\le-2(q+1)+2q(q+1)(q-1)$. Finally $\mathcal S(0)=\sum_\gamma\psi(\gamma)^{-1}=0$, so the sum over the non-squares is $\frac12(A-T)\ge(q+1)\big(q^2+1-q(q-1)\big)=(q+1)^2$. *q.e.d.*

**Lemma 6.3.** The indicator functions of the sets in $\mathcal Y$ span the space of all complex functions on $P(L)$.

**Remark 6.4.** The proof of Theorem 1.4 uses only the lines $\ell(s,t)$ and the equation $\sum_r u(r)=q$; the last step uses only the lines of Lemma 4.2, the spread lines and the fact $|O|=1$. For $q=3$ the bound of Lemma 6.2 is $16$ and the smallest value of the sum over the characters $\psi$ is $32$; for $q=5$ they are $36$ and $48$.

## 8. Remarks and problems

**Remark 8.1.** The computations suggest that the lines $\ell(s,t)$ alone determine $\mathcal L$. A first version of this note finished the proof with these lines only: writing $h_{s,t}$ for the function on directions with $h_{s,t}(\langle s+\mu t\rangle)=\eta(\mu)$ and $h_{s,t}(\langle s\rangle)=h_{s,t}(\langle t\rangle)=0$, the difference of (4) for $(s,t)$ and $(s,\eta_0t)$ gives $\langle w,h_{s,t}\rangle=0$ if $[s]$ lies on $o$ and $\langle w\mp q\delta_o,h_{s,t}\rangle=0$ otherwise, with a sign depending only on the direction of $s$; if for some direction $A\in P_0\setminus\{o\}$ the functions $h_{s,t}$ with $[s]$ on $o$ or on $A$ span the functions with sum $0$, then $w=w_*$ follows. This rank condition was verified by exact computation for all odd prime powers $q<2000$ (for $q\le349$ for all $A$; exactly four $A$ seem to fail for $q=169$ and for $q=289$). The condition is not needed any more, but whether it always holds is open.

**Problem 8.2.** Which Cameron–Liebler line classes are stabilised by a proper subgroup of $C_0$, for instance one of prime order $r$? By Theorem 1.2, $r$ divides $x$. The first case not covered by Corollary 1.3(c) or by  is $q=13$, where $(q^2+1)/2=5\cdot17$; for $r=17$ only $x=85$ remains (§7).

**Problem 8.3.** For $q$ even, is there a class with $0<x<q^2+1$ stabilised by a non-trivial (proper) subgroup of $C$? For $q=8$ there is none for the subgroup of order $13$. For the subgroup of order $5$ only $x=20$ and $x=25$ (and the complementary parameters) remain.

**Remark 8.4.** The group is needed in the last step: the condition $\mathcal L\cap\mathrm{Tan}(Q)=T^{\varepsilon}(Q)$ of Theorem 1.4(b) does not force a Bruen–Drudge class or the complement of one. Let $R\in Q$ and let $\pi$ be the tangent plane of $Q$ at $R$. The $q^2$ lines through $R$ not in $\pi$ are secants, the $q^2$ lines of $\pi$ not through $R$ are external lines, and exchanging these two sets in $\mathrm{BD}^{\varepsilon}(Q)$ changes the characteristic vector by $\chi_{\mathrm{line}(\pi)}-\chi_{\mathrm{star}(R)}$; so the result is again a Cameron–Liebler line class with parameter $(q^2+1)/2$ (the derivation of ). It contains the same tangent lines of $Q$, but neither all nor none of the secants.