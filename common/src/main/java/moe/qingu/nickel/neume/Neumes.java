/*
 * Copyright 2027 QGMoe
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2027 QGMoe
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.neume;

import moe.qingu.nickel.neume.content.LiteralNeume;
import moe.qingu.nickel.util.Either;

import javax.annotation.Nonnull;

public final class Neumes {
    public static final PrimitiveNeume.Closing CLOSING = PrimitiveNeume.Closing.INSTANCE;
    public static final PrimitiveNeume.Cutoff  CUTOFF  = PrimitiveNeume.Cutoff.INSTANCE;
    public static final PrimitiveNeume.Skip    SKIP    = PrimitiveNeume.Skip.INSTANCE;
    public static final PrimitiveNeume.Mask    MASK    = PrimitiveNeume.Mask.INSTANCE;

    @Nonnull
    public static LiteralNeume literal(final @Nonnull String content){
        return new LiteralNeume(content);
    }

    @Nonnull
    public static <T extends Neume<T>> Either<Neume<?>, T, CompoundNeume.Or> skippable(final @Nonnull T neume){
        if(neume.getMode().isCatchAll()) return Either.left(neume);
        return Either.right(neume.or(SKIP));
    }

    @Nonnull
    public static <T extends Neume<T>> Either<Neume<?>, T, CompoundNeume.Or> optional(final @Nonnull T neume){
        if(neume.getMode().isCatchAll()) return Either.left(neume);
        return Either.right(neume.or(CLOSING));
    }

    @Nonnull
    public static <T extends Neume<T>> Either<Neume<?>, T, CompoundNeume.Concatenation> unskippable(final @Nonnull T neume){
        if(neume.getMode().isTerminal()) return Either.left(neume);
        return Either.right(neume.then(CUTOFF));
    }

    private Neumes(){}
}
