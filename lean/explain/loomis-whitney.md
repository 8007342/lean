by: Claude

Let $f$, $g$ and $h$ be functions of two variables, with values from $0$ to infinity. We compare the integral of $f(x,y)\,g(y,z)\,h(x,z)$ over space with the three integrals of $f^2$, $g^2$ and $h^2$ over planes.

## The tool
lean: sq_lintegral_mul_le

The Cauchy–Schwarz inequality, squared:
$$\left(\int a\,b\right)^2 \le \int a^2 \int b^2.$$

## Use it twice
lean: loomis_whitney

First keep $x$ and $y$ fixed and integrate over $z$ only. Put $k(x,y) = \int g(y,z)\,h(x,z)\,dz$. Then
$$k(x,y)^2 \le \int g(y,z)^2\,dz \int h(x,z)^2\,dz.$$

The first factor depends only on $y$ and the second only on $x$. So the integral of $k^2$ over the plane is at most $\iint g^2 \iint h^2$.

Now integrate over $x$ and $y$. The integral over space is $\iint f\,k$, and the second use gives
$$\left(\iint f\,k\right)^2 \le \iint f^2 \iint k^2 \le \iint f^2 \iint g^2 \iint h^2.$$

## Why it speaks of shadows
figure: loomis-whitney-shadows
Take a body and let $f$, $g$ and $h$ be $1$ on its three shadows and $0$ elsewhere. At every point of the body all three are $1$. So the volume of the body is at most the integral on the left, and the integrals on the right are the areas of the shadows.
