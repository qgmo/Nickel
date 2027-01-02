/*
 * Copyright 2026 QGMoe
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
 * 版权所有 2026 QGMoe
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

package moe.qingu.nickel.mc.command.node.parameter;

import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.claim.Claimers;
import moe.qingu.nickel.command.exception.syntax.NickelNumberException;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.node.parameter.TokenizeParameterNode;
import moe.qingu.nickel.command.node.parameter.generic.number.DoubleNode;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.mc.command.source.McCommandSource;
import moe.qingu.nickel.mc.command.source.McSuggestionBackground;
import moe.qingu.nickel.command.claim.Claimer;
import moe.qingu.nickel.reader.InputReader;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;

/**
 * @author QiguaiAAAA
 */
public abstract class MinecraftVec3Node<T,S extends McCommandSource,B extends McSuggestionBackground> extends TokenizeParameterNode.Multi<T,S,B> {

    public static final Claimer<Object> DEFAULT_CLAIMER = input ->{
        final int first = input.read();
        if(first != '~' && !InputReader.isNumber(first)) return ClaimResult.NO;
        if(!input.canRead()) return ClaimResult.MAYBE;
        return Claimers.NUMBER.judge(input);
    };

    protected boolean doCenterBlock = false;

    protected MinecraftVec3Node(@Nonnull final String name,
                                @Nonnull final OptionalMode optional,
                                @Nullable final ICommandNode<? super S,? super B> child,
                                @Nullable final String localizedName,
                                @Nullable final String comment) {
        super(name, optional, child, localizedName, comment);
    }

    @Nonnull
    @Override
    public ClaimResult recognise(@Nonnull final InputReader<? extends S> input) {
        return DEFAULT_CLAIMER.judge(input);
    }

    public final void setDoCenterBlock(final boolean doCenterBlock) {
        this.doCenterBlock = doCenterBlock;
    }

    protected final double parseCoordination(final int base,
                                             final @Nonnull String input,
                                             final boolean centerBlock) throws NickelNumberException {
        final boolean isRelative = input.startsWith("~");

        double res = isRelative ? base : 0.0D;

        if (!isRelative || input.length() > 1) {
            final boolean decimal = input.contains(".");

            res += DoubleNode.getDoubleFromToken(currentBranch, this, isRelative? input.substring(1) : input);

            if (!decimal && !isRelative && centerBlock) res += 0.5d;
        }

        if (res < -3000_0000d)
            throw new NickelNumberException(currentBranch, this, String.format("%.2f", res),
                    NickelNumberException.Type.TOO_MIN, -3000_0000d);
        if (res > 3000_0000d)
            throw new NickelNumberException(currentBranch, this, String.format("%.2f", res),
                    NickelNumberException.Type.TOO_MAX, 3000_0000d);
        return res;
    }
}
