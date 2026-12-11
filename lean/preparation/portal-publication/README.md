# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A moment upper bound for the annealed Potts critical parameter

## Original statement

    Let $q>2$ be real and let $W$ have probability density $f_W$ on $(0,\infty)$ satisfying the assumptions below. The moment $\mu_n$ is given by the first formula for each nonnegative integer $n$ for which it is finite. The next two formulas define the order parameter and criticality function of the zero-field annealed Potts model for $t\ge 0$.
    
    $$\mu_n=\int_0^\infty w^n f_W(w)\,dw.$$
    
    $$F_0(t)=\frac{1}{\mu_1}\int_0^\infty w\,\frac{e^{tw}-1}{e^{tw}+q-1} f_W(w)\,dw.$$
    
    $$K(t)=\frac{1}{\mu_1}\int_0^\infty \log\!\left(\frac{e^{tw}+q-1}{q}\right) f_W(w)\,dw-\frac{q-1}{2q}\,t F_0(t)-\frac{t}{q}.$$
    
    Let $t_c>0$ be the unique positive zero of $K$. Does the following strict inequality hold for every such $q$ and $f_W$?
    
    $$t_c<2\frac{\mu_0}{\mu_1}\log(q-1).$$

## Source or original work

    A. J. E. M. Janssen, Analysis of quantities determining the critical inverse temperature in the annealed Potts model with Pareto vertex weights, arXiv version three, 14 July 2026, Section Six, page seventeen, the right-hand inequality in Equation Eighty-six.

## Definitions and assumptions

    Use the common density domain of the paired moment proposal. The density is nonnegative, has total mass $\mu_0=1$, and has finite fourth moment $\mu_4$. In particular its second moment is finite and $\mu_1>0$. Assume there is an $s>0$ such that $F_0''(s)=0$, $F_0''(t)>0$ for every $0\le t<s$, and $F_0''(t)<0$ for every $t>s$. Under this assumption the source characterizes $t_c$ by the existence and uniqueness of a positive zero of $K$.
